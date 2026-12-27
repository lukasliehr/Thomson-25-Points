#!/usr/bin/env python3
"""Draw the paper illustration. Requires ReportLab and Poppler's pdftoppm."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from make_svg import FACES, EDGES, QUAD, START, frame

HERE = Path(__file__).resolve().parent
INK, MUTED, WIRE, GOLD = "#183956", "#61768b", "#537596", "#b66212"


def illustration(path):
    c = Canvas(str(path), pagesize=(535, 164), invariant=1)
    c.setTitle("The hull and the two choices of diagonal")
    c.setLineJoin(1)
    c.setLineCap(1)

    def poly(pts, stroke, fill, width=1):
        p = c.beginPath()
        p.moveTo(*pts[0])
        for v in pts[1:]:
            p.lineTo(*v)
        p.close()
        c.setStrokeColor(HexColor(stroke))
        c.setFillColor(HexColor(fill))
        c.setLineWidth(width)
        c.drawPath(p, fill=1)

    def point(p, size=2.8):
        c.setStrokeColor(HexColor("#ffffff"))
        c.setFillColor(HexColor(INK))
        c.setLineWidth(.65)
        c.circle(*p, size, stroke=1, fill=1)

    def caption(x, s):
        c.setFillColor(HexColor(MUTED))
        c.setFont("Helvetica", 9.5)
        c.drawCentredString(x, 6, s)

    pts, normals = frame(START - .18, .24)
    xy = [(87 + x * 68, 91 + y * 68) for x, y, z in pts]
    visible = set()
    for f, n in zip(FACES, normals):
        if n[2] <= 0:
            continue
        visible.update(f)
        if f == QUAD:
            colors = (GOLD, "#ffda99")
        else:
            colors = (WIRE, "#ddebf5" if n[1] < -.25 or n[0] > .2 else "#f0f6fb")
        poly([xy[i] for i in f], *colors, .75)
    for i in visible:
        point(xy[i], 2.45)
    caption(87, "The convex hull")
    # Look straight at the exposed quadrilateral for the other two views.
    flat = frame(START, 0)[0]
    for mid, pair in ((272, (0, 11)), (446, (21, 22))):
        q = {i: (mid + 117 * flat[i][0], 91 + 117 * flat[i][1]) for i in QUAD}
        assert tuple(sorted(pair)) not in EDGES
        poly(list(q.values()), GOLD, "#ffebc8", 1.25)
        c.setLineWidth(.9)
        c.setStrokeColor(HexColor("#207664"))
        c.setDash(4, 3)
        c.line(mid - 60, 91, mid + 60, 91)
        c.setDash()
        c.setLineWidth(1.35)
        c.setStrokeColor(HexColor(INK))
        c.line(*q[pair[0]], *q[pair[1]])
        for i, (x, y) in q.items():
            point((x, y))
            c.setFillColor(HexColor(INK))
            c.setFont("Helvetica-Bold", 9)
            c.drawCentredString(x + (10 if x > mid else -10), y + (3 if y > 91 else -9), str(i))
        caption(mid, f"Diagonal ({pair[0]}, {pair[1]})")
    c.showPage()
    c.save()


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        drawing = Path(work) / "hull.pdf"
        illustration(drawing)
        subprocess.run(["pdftoppm", "-png", "-r", "360", "-singlefile", drawing, HERE / "hull"], check=True)
