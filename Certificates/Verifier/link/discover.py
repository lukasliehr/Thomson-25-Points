"""Generate proposed coefficients in a fresh directory, without modifying proof inputs."""

from star import starfit
from pair import pairfit
from boundary import bfit
from joint import joint
from pathlib import Path
import numpy as np
import json
import sys


def export(name, coefficients, allowance):
    coefficients[13] -= 0.000002
    coefficients[14] -= allowance
    data = np.rint(coefficients * 1e11).astype(int).tolist()
    (dest / (name + ".json")).write_text(json.dumps(data) + "\n")


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    dest.mkdir()
    export("cut", bfit(0.009, 0.925, 0, 4.7), 0.00032)
    export("joint", joint(0.007), 0.000115)
    export("star", starfit(0.014, 0.925, 1), 0.0005)
    for name in ["short", "long", "none"]:
        export(name, pairfit(0.012, 0.925, name), 0.0006)
