from structure import wheel
from search import run
from pathlib import Path
import sys

if __name__ == "__main__":
    run([("w" + s, wheel(s)) for s in sys.argv[1:]], Path("proposals"), long=True)
