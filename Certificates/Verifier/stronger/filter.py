"""Find or verify ternary label witnesses. Output original rows for all unproved words."""

from pathlib import Path
from itertools import combinations_with_replacement
from tempfile import TemporaryDirectory
import argparse
import subprocess
if __package__:
    from .verify import verify
else:
    from verify import verify

HERE = Path(__file__).resolve().parent
LIMIT = 2438127603000
PAIRS = list(combinations_with_replacement(range(3), 2))
FACES = list(combinations_with_replacement(range(9), 3))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def parse(word):
    """Validate the oriented links and find the three opposite labels of each face."""
    adjacency = [tuple(ord(c) - 97 for c in row) for row in word.split(",")]
    require(len(adjacency) == 25, "wrong vertex count")
    across = {}
    for i, row in enumerate(adjacency):
        require(
            3 <= len(row) < 25 and len(set(row)) == len(row) and i not in row,
            "wrong link",
        )
        require(all(0 <= j < 25 for j in row), "bad vertex")
        for j, k in zip(row, row[1:] + row[:1]):
            require((j, k) not in across, "repeated directed edge")
            across[j, k] = i
    require(len(across) == 138, "wrong edge count")
    faces = []
    for (j, k), i in across.items():
        require(
            across.get((i, j)) == k and across.get((k, i)) == j and (k, j) in across,
            "inconsistent directed face",
        )
        if i < min(j, k):
            faces.append(((i, j, k), (across[k, j], across[i, k], across[j, i])))
    require(len(faces) == 46, "wrong face count")
    return faces


def evaluate(raw, word, colors):
    require(len(colors) == 25 and all(z in "012" for z in colors), "invalid colors")
    lab = list(map(int, colors))
    n = [lab.count(c) for c in range(3)]
    price = sum(n[i] * v for i, v in enumerate(raw["D"]))
    for (i, j), v in zip(PAIRS, raw["C"]):
        price += v * (n[i] * n[j] if i != j else n[i] * (n[i] - 1) // 2)
    table = dict(zip(FACES, raw["T"]))
    for vertices, opposite in parse(word):
        key = tuple(sorted(3 * lab[i] + lab[j] for i, j in zip(vertices, opposite)))
        price += table[key]
    return price - LIMIT


def find(raw, words, starts):
    """No output of the external program is trusted without the price check."""
    require(1 <= starts <= 1000000, "invalid number of starts")
    for word in words:
        parse(word)
    with TemporaryDirectory() as where:
        prog = Path(where) / "seek"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", str(HERE / "seek.cpp"), "-o", str(prog)],
            check=True,
        )
        coefficients = [-LIMIT] + raw["D"] + raw["C"] + raw["T"]
        stream = " ".join(map(str, coefficients)) + "\n" + "\n".join(words) + "\n"
        result = subprocess.run(
            [str(prog), str(starts)],
            input=stream,
            text=True,
            capture_output=True,
            check=True,
        )
        lines = result.stdout.splitlines()
    require(len(lines) == len(words), "wrong search line count")
    return {word: s for word, s in zip(words, lines) if s != "-"}


def read_witnesses(path):
    cert = {}
    for line in path.read_text().splitlines():
        word, labels = line.split()
        require(word not in cert, "duplicate label witness")
        cert[word] = labels
    return cert


def filter_rows(raw, inputs, witnesses, remaining, starts=None):
    """raw must be the result of verify(third.json)."""
    require(
        "transfer" in raw and len(raw["D"]) == 3, "expected a ternary transfer table"
    )
    rows = []
    for path in inputs:
        for line in path.read_text().splitlines():
            identifier, word = line.split()
            rows.append((line, word))
    words = list(dict.fromkeys(word for line, word in rows))
    if starts is None:
        cert = read_witnesses(witnesses)
    else:
        cert = find(raw, words, starts)
    for word, labels in cert.items():
        require(
            evaluate(raw, word, labels) >= 0, "failed label certificate for " + word
        )
    survivors = [line for line, word in rows if word not in cert]
    if starts is not None:
        witnesses.write_text(
            "".join(f"{word} {labels}\n" for word, labels in cert.items())
        )
    remaining.write_text("".join(f"{s}\n" for s in survivors))
    print(
        "Input",
        len(rows),
        "excluded",
        len(rows) - len(survivors),
        "remaining",
        len(survivors),
        flush=True,
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--find", action="store_true", help="create a fresh witness file, then check it"
    )
    ap.add_argument("--starts", type=int, default=300)
    ap.add_argument("--witnesses", required=True, type=Path)
    ap.add_argument("--remaining", required=True, type=Path)
    ap.add_argument("inputs", nargs="+", type=Path)
    args = ap.parse_args()
    require(
        len({x.resolve() for x in args.inputs + [args.witnesses, args.remaining]})
        == len(args.inputs) + 2,
        "paths must be distinct",
    )
    raw = verify(HERE / "third.json")
    filter_rows(
        raw,
        args.inputs,
        args.witnesses,
        args.remaining,
        args.starts if args.find else None,
    )


if __name__ == "__main__":
    main()
