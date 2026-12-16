"""Generate and screen all map cases locally. Each part is restartable."""

from pathlib import Path
import argparse, concurrent.futures, hashlib, subprocess, re, os, time, json


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def require(ok):
    if not ok:
        raise ArithmeticError("enumeration log does not match output")


def collect(log, path):
    lines = log.read_text().splitlines()

    def read(key):
        (row,) = [l for l in lines if l.startswith(key + " ")]
        return [int(x) for x in row.split()[1:]]

    levels = read("stages")
    tables = [read("table1"), read("table2")]
    (n,) = read("scored")
    (rest,) = read("open")
    labels = re.findall(
        r"(\d+)=(\d+)", next(l for l in lines if l.startswith("by-degree4"))
    )
    cpu = float(re.search("cpu=([0-9.]+) sec", lines[-1])[1])
    require(n == levels[-1] == sum(int(c) for _, c in labels))
    require(n == rest + sum(map(sum, tables)))
    require(
        len(path.read_text().splitlines()) == rest and int(lines[-1].split()[0]) == rest
    )
    return dict(
        cpu=cpu,
        stages=levels,
        hist=dict(labels),
        tables=tables,
        open=rest,
        sha256=digest(path),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--mod", type=int, default=512)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--nice", type=int, default=5)
    opts = parser.parse_args()
    root = opts.directory.resolve()
    root.mkdir(exist_ok=True, parents=True)
    require(opts.mod > 0 and opts.jobs > 0 and 0 <= opts.nice <= 19)
    exe = opts.exe.resolve()
    start = time.monotonic()
    key = digest(exe) + "-" + str(opts.mod)
    if (root / "campaign.txt").exists():
        require((root / "campaign.txt").read_text().strip() == key)
    else:
        (root / "campaign.txt").write_text(key + "\n")
    os.nice(opts.nice)

    def part(i):
        name = "high" if i < 0 else f"m{i:04}"
        args = ["-c5a", "25"] if i < 0 else ["-c4a", "25", f"{i}/{opts.mod}"]
        path = root / (name + ".out")
        log = root / (name + ".log")
        tmp = root / (name + ".new")
        if not path.exists():
            if tmp.exists():
                tmp.unlink()
            with open(log, "w") as record:
                subprocess.run(
                    [exe, *args, tmp.name],
                    cwd=root,
                    stdout=subprocess.DEVNULL,
                    stderr=record,
                    check=True,
                )
            collect(log, tmp)
            os.replace(tmp, path)
        return name, collect(log, path)

    results = {}
    with concurrent.futures.ThreadPoolExecutor(opts.jobs) as tp:
        futures = [tp.submit(part, i) for i in range(-1, opts.mod)]
        for future in concurrent.futures.as_completed(futures):
            name, row = future.result()
            results[name] = row
            sec = time.monotonic() - start
            print(
                name,
                len(results),
                f"{sec:.2f}",
                sum(r["stages"][-1] for r in results.values()),
                sum(r["open"] for r in results.values()),
                round(sum(r["cpu"] for r in results.values()), 2),
                flush=True,
            )
    (root / "records.json").write_text(
        json.dumps(results, sort_keys=True, indent=1) + "\n"
    )
    survivors = "".join((root / (s + ".out")).read_text() for s in sorted(results))
    (root / "open.txt").write_text(survivors)
    print(
        "Census finished. Surviving graphs still need proof.",
        len(survivors.splitlines()),
    )


if __name__ == "__main__":
    main()
