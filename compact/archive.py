"""Build the portable core replay from a clean Git checkout."""

from pathlib import Path
import argparse, hashlib, subprocess, zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_FOLDERS = {
    "bridge",
    "finish",
    "evidence",
    "patterns",
    "forces",
    "patches",
    "facets",
    "focus",
    "reach",
    "dual",
    "double",
    "single",
    "rank",
    "lens",
    "net",
    "closing",
    "wide",
}
CORE_XZ = {
    "consistency/batch01.xz",
    "consistency/batch02.xz",
    "consistency/batch03.xz",
    "enclosure/closed.xz",
    "fast/high.out.xz",
    "frontier/trees.xz",
    "run/census.xz",
    "metricplus/table.xz",
    "metricplus/matrices.xz",
    "metricplus/trees.xz",
    "anchors/match.xz",
    "globalplus/radial.xz",
    "refined/flat0.xz",
    "refined/flat2.xz",
    "refined/flat99.xz",
}


def keep(path):
    if path.parts[0] in SKIP_FOLDERS:
        return False
    if len(path.parts) == 1:
        return path.name in {"verify.py", "requirements.txt", "SMALL.md"}
    if path.suffix == ".xz":
        return (
            str(path) in CORE_XZ
            or str(path).startswith(("rigorous/closed", "remaining/extra"))
            or path.name.endswith(".colors.xz")
        )
    if path.parts[0] == "refined":
        return path.name in {
            "hulls.py",
            "prove.cpp",
            "QUADS.md",
            "four.txt",
            "FRAME.md",
            "frame25.txt",
            "frame.py",
            "geometry.py",
        }
    if path.parts[0] == "globalplus" and path.name in {"counts.py", "count.cpp"}:
        return False
    if path.parts[0] == "run":
        return path.name in {"census.json", "high_left.txt", "mixed_left.txt"}
    if path.parts[0] == "engine" and path.name in {"account.py", "replay.sh"}:
        return False
    if path.parts[0] == "compact" and path.name in {"archive.py"}:
        return False
    if path.parts[0] == "rigorous" and path.name in {
        "diagonals.cpp",
        "diagonals.py",
        "refine.py",
        "grow.cpp",
    }:
        return False
    if (
        path.parts[0] == "tube"
        and path.suffix == ".py"
        and path.name not in {"centers.py", "moments.py"}
    ):
        return False
    if (
        path.parts[0] == "cells"
        and path.suffix in {".cpp", ".py"}
        and path.name not in {"check.py", "partition.py", "replay.cpp"}
    ):
        return False
    if path.parts[0] == "fast" and path.name not in {
        "README.md",
        "records.py",
        "tables.py",
        "verify.py",
        "verify.h",
        "graph.h",
        "match.py",
        "check.cpp",
    }:
        return False
    if path.parts[0] == "flips" and path.name not in {
        "README.md",
        "check.py",
        "maps.py",
        "hub.txt",
        "settings.h",
        "prove.cpp",
    }:
        return False
    return True


def create(dest):
    names = (
        subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        .decode()
        .split(chr(0))
    )
    paths = [Path(name) for name in names if name and keep(Path(name))]
    tag = "Thomson25-core/"
    with zipfile.ZipFile(
        dest, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=5
    ) as z:
        checks = []
        for p in sorted(paths + [Path("README.md")], key=str):
            data = (
                ROOT / ("compact/CORE.md" if str(p) == "README.md" else p)
            ).read_bytes()
            checks.append(hashlib.sha256(data).hexdigest() + "  " + str(p) + "\n")
            z.writestr(
                tag + str(p),
                data,
                compress_type=zipfile.ZIP_STORED
                if p.suffix == ".xz"
                else zipfile.ZIP_DEFLATED,
            )
        z.writestr(tag + "SHA256SUMS", "".join(checks))
    with zipfile.ZipFile(dest) as z:
        if z.testzip() is not None:
            raise ArithmeticError("archive damaged")
    print("Core files", len(paths) + 2, "bytes", dest.stat().st_size)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("destination", type=Path)
    create(p.parse_args().destination)
