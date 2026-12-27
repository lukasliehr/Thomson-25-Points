#!/usr/bin/env python3
"""Verify the grouped inputs and optionally restore the standalone replay layout.

This step uses only the Python standard library. The numerical checker is
the restored finish/direct.sh driver. No certificate is compiled here.
"""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREFIX = {
    "Reference": "local",
    "Geometry": "",
    "Census": "",
    "Neighborhoods": "",
    "Exclusions": "",
    "Final": "finish",
    "Verifier": "",
}


def manifest(path):
    rows = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        key = PurePosixPath(name)
        if (key.is_absolute() or ".." in key.parts or str(key) != name
                or not key.parts or key in rows or "\\" in name
                or len(digest) != 64 or len(bytes.fromhex(digest)) != 32):
            raise ValueError(f"Invalid entry in {path.name}: {name!r}")
        rows[key] = digest
    return rows


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(destination=None):
    original = manifest(HERE / "Records/standalone.sha256")
    expected = {p: d for p, d in original.items() if p.suffix not in (".md", ".log")}
    files = manifest(HERE / "MANIFEST.sha256")
    restored = {}
    if len(original) != 558 or len(files) != 414:
        raise ValueError("Unexpected number of inputs")
    for name, sha in files.items():
        group, *rest = name.parts
        key = PurePosixPath(PREFIX[group], *rest)
        if key in restored or expected.get(key) != sha:
            raise ValueError(f"Mismatch with the standalone manifest: {name}")
        source = HERE / name
        if source.resolve() != source or not source.is_file():
            raise ValueError(f"Missing file or unexpected link: {name}")
        target = source
        if destination is not None:
            target = destination / key
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            if target.suffix == ".sh":
                target.chmod(0o755)
        if digest(target) != sha:
            raise ValueError(f"Checksum mismatch: {name}")
        restored[key] = sha
    if restored != expected:
        raise ValueError("Incomplete coverage of the original program and data files")
    if destination is not None:
        sums = "".join(f"{sha}  {key}\n" for key, sha in sorted(restored.items()))
        (destination / "SHA256SUMS").write_text(sums, encoding="utf-8")
    print(f"Matched {len(restored)} files to the standalone proof. No numerical tests run.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="verify hashes only")
    mode.add_argument("directory", nargs="?", type=Path, help="a new output directory")
    args = parser.parse_args()
    if args.check:
        verify()
        return
    dest = args.directory.absolute()
    if dest.exists() or dest.is_symlink():
        parser.error(f"destination exists: {dest}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest.parent) as temp:
        root = Path(temp) / "proof"
        root.mkdir()
        verify(root)
        root.rename(dest)
    print(f"Restored the replay tree at {dest}")


if __name__ == "__main__":
    main()
