"""Rigorous checks for two complete graphs with degree-four vertices."""

from pathlib import Path
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from graphs.check import verify, arb

if __name__ == "__main__":
    for i in [2275, 3861]:
        path = Path(__file__).with_name(f"cert_{i}.json")
        eps = arb(json.loads(path.read_text())["pilot_eps"])
        if not eps > 0:
            raise ValueError("bad tolerance")
        verify(path, eps=eps)
