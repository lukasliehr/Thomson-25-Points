"""Capture the complete first-stage residual census and cross-check every shard."""

from pathlib import Path
import argparse, lzma, json
from enumerate import collect, require

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = args.source
    meta = json.loads((source / "records.json").read_text())
    require(set(meta) == {"high"} | {f"m{i:04}" for i in range(512)})
    data = {}
    for name in sorted(meta):
        p = source / (name + ".out")
        require(meta[name] == collect(source / (name + ".log"), p))
        data[name] = p.read_text()
    require(
        lzma.decompress((ROOT / "fast/high.out.xz").read_bytes())
        == data["high"].encode()
    )
    require("".join(data.values()) == (source / "open.txt").read_text())
    args.output.mkdir(exist_ok=True, parents=True)
    (args.output / "census.json").write_text(
        json.dumps(meta, sort_keys=True, indent=1) + "\n"
    )
    (args.output / "census.xz").write_bytes(
        lzma.compress(json.dumps(data, sort_keys=True).encode())
    )
    print("program CPU seconds", sum(r["cpu"] for r in meta.values()))
    print("rows scored", sum(r["stages"][-1] for r in meta.values()))
    print("remaining", sum(r["open"] for r in meta.values()))


if __name__ == "__main__":
    main()
