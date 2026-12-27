"""Verify the covers localID.xz of this directory. On some of their regions only a ball of entry.py is good enough.

python -B wide/regions.py --jobs N [--map ID]

This replays the original larger-radius test after bridge/cover/check.py.
For the stronger exclusion independent of these radii see bridge/map66/check.py.
"""

import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from closing import check as closing
from lens import union
from wide import entry


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--map", type=int, action="append")
    a = p.parse_args()
    entry.enlarge(union)
    first = closing.inputs()
    closing.localisations(first, set(a.map or first), a.jobs, HERE)
    print("These results depend on the larger balls of wide/README.md.")


if __name__ == "__main__":
    main()
