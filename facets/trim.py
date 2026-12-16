"""Write just the price pairs that can still be needed for a smaller map list."""

import argparse
import lzma
from pathlib import Path
from verify import HERE, REFERENCE, flips, coverage, pairs, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maps", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--payload", type=Path, default=HERE / "diagonals.xz")
    args = parser.parse_args()
    require(
        args.output.resolve()
        not in {args.maps.resolve(), args.payload.resolve(), REFERENCE.resolve()},
        "use a fresh output",
    )
    original = flips.words(REFERENCE)
    maps = flips.words(args.maps)
    require(
        bool(maps) and maps.items() <= original.items(), "not a subset of the 69 words"
    )
    data = pairs(original, args.payload)
    possible, _ = coverage(maps, set())
    active = {s: v for s, v in data.items() if s in possible}
    require(not coverage(maps, set(active))[0], "incomplete state cover")
    raw = (
        str(2 * len(active)).encode()
        + b"\n"
        + b"".join(v for pair in active.values() for v in pair)
    )
    args.output.write_bytes(lzma.compress(raw, preset=6))
    print("Selected", len(active), "price pairs. Verify this payload before use.")


if __name__ == "__main__":
    main()
