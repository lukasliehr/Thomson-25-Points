"""Recheck all proof obligations for the two tables before compiling a scanner."""

import sys
from pathlib import Path
from verify import verify, HERE, S


def output(files, out):
    tbl = [verify(p) for p in files]
    text = ["// Integer table, 10^10 scale. The global cutoff is already subtracted."]
    text.append("constexpr int table_count = %d;" % len(tbl))
    text.append("constexpr int64_t data25[table_count][169] = {")
    for t in tbl:
        if len(t["vertex"]) != 3 or len(t["face"]) != 165:
            raise ArithmeticError()
        row = [t["base"][0] - 2438127603000] + t["vertex"] + t["face"]
        if len(row) != 169 or any(abs(x) >= 2**52 for x in row):
            raise ArithmeticError()
        text.append("{" + ",".join(str(v) for v in row) + "},")
    text.append("};")
    out.write_text("\n".join(text) + "\n")


if __name__ == "__main__":
    output([HERE / "table1.json", HERE / "table2.json"], Path(sys.argv[1]))
