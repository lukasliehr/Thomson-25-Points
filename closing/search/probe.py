"""Estimate the number of regions that search.py will need. Discovery only.

usage: probe.py WORK MAP... --jobs N --hours H [--wide]

A descent starts at the whole domain and goes to one of the two parts of every cut with probability 1/2 until it reaches a closed
region. If its depth is d, the mean of 2^d over descents is the number of regions of the complete tree (Knuth 1975). The estimate
has no bias but a large variance. The parts of the tree that are visited stay in WORK, where search.py can continue. The program
ends after --hours or after a thousand descents for every map.
"""

from pathlib import Path
import argparse
import random
import threading
import time
import numpy as np

from search import Map, build, set_limits


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("work", type=Path)
    p.add_argument("maps", type=int, nargs="+")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--hours", type=float, default=0.5)
    p.add_argument("--wide", action="store_true", help="use the larger balls of wide/entry.py")
    a = p.parse_args()
    set_limits(a.wide)
    a.work.mkdir(parents=True, exist_ok=True)
    work = a.work.resolve()
    exe = build(work)
    maps = [Map(i, work, exe) for i in a.maps]
    for m in maps:
        m.prepare()
    depths = {m.i: [] for m in maps}
    lock, busy, end = threading.Lock(), set(), time.time() + 3600 * a.hours

    def descend(m, rng):
        """Depth of the closed region at the end of a random descent, or None if time runs out"""
        name = m.root
        while time.time() < end:
            path = m.dir / f"{name}.node"
            tag = path.read_text() if path.exists() else ""
            if tag.startswith("L"):
                return len(name) - len(m.root)
            if tag.startswith("S"):
                name += rng.choice("01")
                continue
            with lock:
                free = name not in busy
                busy.add(name)
            if not free:
                time.sleep(0.5)
                continue
            text = m.walk(name, m.dir, 600, SINGLE="1")
            with lock:
                busy.discard(name)
            if not text.startswith(("leaf", "split")):
                raise RuntimeError(f"walker failed at {name}: {text[:200]}")

    def worker(seed):
        rng = random.Random(seed)
        while time.time() < end and (few := [m for m in maps if len(depths[m.i]) < 1000]):
            m = rng.choice(few)
            d = descend(m, rng)
            if d is not None:
                with lock:
                    depths[m.i].append(d)

    threads = [threading.Thread(target=worker, args=(k,)) for k in range(a.jobs)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    for i, d in depths.items():
        n = 2.0 ** np.array(d)
        if d:
            print(f"map {i}: {len(d)} descents, {n.mean():.0f} regions, standard error {n.std() / len(d) ** 0.5:.0f}, depth {min(d)} to {max(d)}")
        else:
            print(f"map {i}: no complete descent")


if __name__ == "__main__":
    main()
