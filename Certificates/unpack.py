#!/usr/bin/env python3
"""Get the archives with the data modules of the certificates, check them, unpack them, and check all Lean modules.

    python3 Certificates/unpack.py                  everything: archives, their digests, unpacking, digests of the modules
    python3 Certificates/unpack.py --from FOLDER    the same with archives that lie in FOLDER
    python3 Certificates/unpack.py --check          only compare the modules with Certificates/MANIFEST.sha256
    python3 Certificates/unpack.py --clean          remove the unpacked modules again (the archives stay)

The archives are the files of the release `certificates` of this repository. The program looks for them in the
folder `Certificates/archives` (or in FOLDER). Archives that are not there are downloaded into this folder by the
GitHub command line program: `gh release download certificates`. Without `gh`, download the files of the release
in a browser and put them into this folder.

`ARCHIVES.sha256` lists the SHA-256 of every archive. The program compares all archives with this list BEFORE it
unpacks anything, and it stops if an archive is missing or differs.

The file `<Name>.lean` of an archive is the module `T25.<Name>` of the Lake library `T25`, and Lean needs it as
`LeanCode/T25/<Name>.lean`; this program writes these files.

`MANIFEST.sha256` lists the SHA-256 of every Lean module of the three libraries (`LeanCode/CAP`,
`LeanCode/CAPNumeral`, `LeanCode/T25`), a data module in its unpacked form, with paths relative to the root of
the repository. Both lists have the format of `sha256sum`. The program needs Python 3 and its standard library
only. The option `--jobs N` sets the number of processes (default: all cores).
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
MANIFEST = os.path.join(HERE, "MANIFEST.sha256")
ARCHIVES = os.path.join(HERE, "ARCHIVES.sha256")
TARGET = "LeanCode/T25"
RELEASE = "certificates"


def read_list(path):
    digests = {}
    with open(path, encoding="utf-8") as lines:
        for line in lines:
            line = line.rstrip("\n")
            if line:
                digest, name = line.split("  ", 1)
                digests[name] = digest
    return digests


def digest_of_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            block = f.read(1 << 20)
            if not block:
                return h.hexdigest()
            h.update(block)


def download(names, folder, repo):
    """Download the missing archives of the release with `gh`."""
    if shutil.which("gh") is None:
        return "the program `gh` was not found"
    os.makedirs(folder, exist_ok=True)
    command = ["gh", "release", "download", RELEASE, "--dir", folder, "--skip-existing"]
    if repo:
        command += ["--repo", repo]
    for name in names:
        command += ["--pattern", name]
    print(f"downloading {len(names)} archives of the release `{RELEASE}` into {folder}", flush=True)
    done = subprocess.run(command, cwd=REPO)
    return None if done.returncode == 0 else f"`gh release download {RELEASE}` ended with exit code {done.returncode}"


def check_archive(job):
    path, digest = job
    if not os.path.exists(path):
        return path, "MISSING"
    return path, "ok" if digest_of_file(path) == digest else "MISMATCH"


def modules_of(path):
    """Yield the path `LeanCode/T25/<Name>.lean` and the contents of every module of an archive."""
    with tarfile.open(path, "r:xz") as archive:
        for member in archive:
            if not (member.isfile() and re.fullmatch(r"[A-Za-z0-9_]+\.lean", member.name)):
                raise ValueError(f"unexpected entry {member.name!r} in {path}")
            yield TARGET + "/" + member.name, archive.extractfile(member).read()


def unpack_archive(job):
    path, digests = job
    states = []
    for module, data in modules_of(path):
        target = os.path.join(REPO, *module.split("/"))
        digest = digests.get(module)
        if digest is None:
            states.append((module, "NOT IN THE MANIFEST"))
        elif hashlib.sha256(data).hexdigest() != digest:
            states.append((module, "MISMATCH"))
        elif os.path.exists(target) and digest_of_file(target) == digest:
            states.append((module, "kept"))
        else:
            with open(target + ".part", "wb") as f:
                f.write(data)
            os.replace(target + ".part", target)
            states.append((module, "unpacked"))
    return path, states


def clean():
    """Remove the data modules; LeanCode/T25/.gitignore lists them."""
    removed = 0
    with open(os.path.join(REPO, *TARGET.split("/"), ".gitignore"), encoding="utf-8") as lines:
        for line in lines:
            name = line.strip().lstrip("/")
            path = os.path.join(REPO, *TARGET.split("/"), name)
            if re.fullmatch(r"[A-Za-z0-9_]+\.lean", name) and os.path.exists(path):
                os.remove(path)
                removed += 1
    return removed


def check_one(job):
    module, digest = job
    target = os.path.join(REPO, *module.split("/"))
    if not os.path.exists(target):
        return module, "MISSING"
    return module, "ok" if digest_of_file(target) == digest else "MISMATCH"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--from", dest="folder", default=os.path.join(HERE, "archives"),
                        help="folder of the archives (default: Certificates/archives)")
    parser.add_argument("--repo", help="repository of the release as OWNER/NAME (default: the origin of this clone)")
    parser.add_argument("--check", action="store_true", help="only compare the modules with the manifest")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked modules")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = parser.parse_args()

    if args.clean:
        print(f"removed {clean()} unpacked modules")
        return 0
    manifest = read_list(MANIFEST)
    folder = os.path.abspath(args.folder)
    bad = []
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        if not args.check:
            listed = read_list(ARCHIVES)
            missing = [name for name in listed if not os.path.exists(os.path.join(folder, name))]
            trouble = download(missing, folder, args.repo) if missing else None
            wrong = [(os.path.basename(path), state)
                     for path, state in pool.map(check_archive, [(os.path.join(folder, n), h) for n, h in listed.items()])
                     if state != "ok"]
            if wrong:
                if trouble:
                    print(trouble, file=sys.stderr)
                for name, state in wrong[:20]:
                    print(f"  {state}: {name}", file=sys.stderr)
                print(f"STOPPED, nothing was unpacked: {len(wrong)} of the {len(listed)} archives in {folder} are missing "
                      f"or differ from Certificates/ARCHIVES.sha256. They are the files of the release `{RELEASE}` of "
                      "this repository.", file=sys.stderr)
                return 1
            print(f"archives: {len(listed)}, all with the digest of ARCHIVES.sha256", flush=True)
            os.makedirs(os.path.join(REPO, *TARGET.split("/")), exist_ok=True)
            packed = sorted((os.path.join(folder, name) for name in listed), key=lambda p: (-os.path.getsize(p), p))
            counts = {}
            for path, states in pool.map(unpack_archive, [(path, manifest) for path in packed]):
                print(f"  {os.path.basename(path)}: {len(states)} data modules", flush=True)
                for module, state in states:
                    counts[state] = counts.get(state, 0) + 1
                    if state not in ("kept", "unpacked"):
                        bad.append((module, state))
            print("data modules: " + ", ".join(f"{n} {state}" for state, n in sorted(counts.items())))
        agree = 0
        for module, state in pool.map(check_one, sorted(manifest.items()), chunksize=8):
            if state == "ok":
                agree += 1
            else:
                bad.append((module, state))
    print(f"modules of the manifest: {len(manifest)}; with the digest of the manifest: {agree}")
    for module, state in bad[:20]:
        print(f"  {state}: {module}", file=sys.stderr)
    if bad:
        print(f"FAILED: {len({module for module, _ in bad})} modules are missing or differ from the manifest", file=sys.stderr)
        return 1
    print("all modules agree with the manifest")
    return 0


if __name__ == "__main__":
    sys.exit(main())
