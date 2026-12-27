#!/usr/bin/env python3
"""Reproduce the rotating convex hull from the published coordinate and facet tables.

The SVG uses standard declarative animation. The initial frame is also a
static view for viewers that do not animate SVG. All indices start at zero.
"""
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLES = HERE.parent / "Certificates/Reference"
POINTS = [tuple(map(float, s.split())) for s in (TABLES / "points.txt").read_text().splitlines()]
FACES = [tuple(map(int, s.split())) for s in (TABLES / "faces.txt").read_text().splitlines()]
QUAD, = [f for f in FACES if len(f) == 4]
FIXED = {i for i, p in enumerate(POINTS) if p[2] == 0}
EDGES = {}
for index, f in enumerate(FACES):
    for i, j in zip(f, f[1:] + f[:1]):
        EDGES.setdefault(tuple(sorted((i, j))), []).append(index)
assert len(EDGES) == 68 and all(len(fs) == 2 for fs in EDGES.values())
assert len(POINTS) == 25 and len(FACES) == 45 and len(FIXED) == 5
assert all((x, y, -z) in POINTS for x, y, z in POINTS)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def minus(u, v):
    return tuple(a - b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b * z - c * y, c * x - a * z, a * y - b * x


def normal(face):
    a, b, c = (POINTS[i] for i in face[:3])
    n = cross(minus(b, a), minus(c, a))
    k = math.copysign(math.sqrt(dot(n, n)), dot(n, a))
    n = tuple(x / k for x in n)
    for i, p in enumerate(POINTS):
        gap = dot(n, minus(a, p))
        assert abs(gap) < 1e-10 if i in face else gap > 1e-6
    return n


NORMALS = list(map(normal, FACES))
START = math.atan2(sum(POINTS[i][1] for i in QUAD), sum(POINTS[i][0] for i in QUAD))


def frame(angle, tilt=0.24):
    """Orthographic view. Positive depth points towards the reader."""
    ca, sa = math.cos(angle), math.sin(angle)
    cs, ss = math.cos(tilt), math.sin(tilt)
    axes = ((-sa, ca, 0), (-ss * ca, -ss * sa, cs), (cs * ca, cs * sa, ss))

    def project(p):
        return tuple(dot(axis, p) for axis in axes)

    return [project(p) for p in POINTS], [project(n) for n in NORMALS]


def shade(v):
    u = min(1.0, max(0.0, 0.5 + 9 * v))
    return u * u * (3 - 2 * u)


def num(v):
    return f"{v:.2f}".rstrip("0").rstrip(".")


def sequence(tag, attrs, **series):
    parts = [f"<{tag} {attrs}"]
    animations = []
    for key, values in series.items():
        name = key.replace("_", "-")
        values = list(values)
        parts.append(f' {name}="{values[0]}"')
        if any(value != values[0] for value in values):
            animations.append(
                f'<animate attributeName="{name}" dur="26s" repeatCount="indefinite" '
                f'values="{";".join(values)}"/>'
            )
    return "".join(parts) + ">" + "".join(animations) + f"</{tag}>"


def render():
    cx, cy, r = 224, 217, 183
    # A full revolution is needed. The nontrivial symmetry is a reflection.
    frames = [frame(START - 0.12 + math.tau * j / 96) for j in range(96)]
    frames.append(frames[0])

    def xy(p):
        return num(cx + r * p[0]), num(cy - r * p[1])

    parts = ['''<svg xmlns="http://www.w3.org/2000/svg" width="876" height="438" viewBox="0 0 876 438"
  role="img" aria-labelledby="title description" font-family="Inter,DejaVu Sans,Arial,sans-serif">
<title id="title">The minimizing configuration of 25 charges on the sphere</title>
<desc id="description">A rotating hull with 44 triangular faces and one golden quadrilateral. Five green points lie in the reflection plane. The other twenty form ten blue pairs.</desc>
<defs>
<radialGradient id="sphere" cx=".35" cy=".28" r=".75">
  <stop stop-color="#fff"/><stop offset=".75" stop-color="#e6f0f9"/><stop offset="1" stop-color="#bed2e5"/>
</radialGradient>
<radialGradient id="blue" cx=".32" cy=".24" r=".8">
  <stop stop-color="#accff8"/><stop offset=".48" stop-color="#3672c4"/><stop offset="1" stop-color="#12376e"/>
</radialGradient>
<radialGradient id="green" cx=".32" cy=".24" r=".8">
  <stop stop-color="#a8e7ce"/><stop offset=".48" stop-color="#14886f"/><stop offset="1" stop-color="#04493c"/>
</radialGradient>
<radialGradient id="shadow">
  <stop stop-color="#193b5e" stop-opacity=".17"/><stop offset="1" stop-color="#193b5e" stop-opacity="0"/>
</radialGradient>
</defs>
<rect x=".5" y=".5" width="875" height="437" rx="14" fill="#f8fafc" stroke="#dce4ec"/>
<ellipse cx="224" cy="413" rx="148" ry="12" fill="url(#shadow)"/>
<circle cx="224" cy="217" r="183" fill="url(#sphere)" stroke="#b6cadb"/>
<ellipse cx="224" cy="217" rx="183" ry="43.5" fill="#15876d" fill-opacity=".06" stroke="#16826e" stroke-opacity=".48" stroke-dasharray="4 5"/>''']
    for k, f in enumerate(FACES):
        is_quad = f == QUAD
        fill = "#efa939" if is_quad else "#194d85"
        def opacity(n):
            if is_quad:
                return num(0.13 + 0.56 * shade(n[2]))
            darkness = 1 - max(0, dot(n, (-0.5, 0.6, 0.62)))
            return num((0.025 + 0.15 * darkness) * shade(n[2]))
        parts.append(sequence("polygon", f'fill="{fill}"',
            points=(" ".join(",".join(xy(P[i])) for i in f) for P, _ in frames),
            fill_opacity=(opacity(N[k]) for _, N in frames)))
    for (i, j), (a, b) in EDGES.items():
        gold = FACES[a] == QUAD or FACES[b] == QUAD
        attrs = 'stroke="#ba6810" stroke-width="2.7"' if gold else 'stroke="#2e537d" stroke-width="1.48"'
        parts.append(sequence("path", attrs,
            d=("M" + " ".join(xy(P[i])) + "L" + " ".join(xy(P[j])) for P, _ in frames),
            opacity=(num(.14 + .75 * shade(max(N[a][2], N[b][2]))) for _, N in frames)))
    # Back points are drawn first. The silhouette keeps the exact projected center.
    for front in (False, True):
        for i in range(len(POINTS)):
            color = "green" if i in FIXED else "blue"
            coords = [xy(P[i]) for P, _ in frames]
            weight = [shade(P[i][2] + .02) for P, _ in frames]
            parts.append(sequence("circle", f'fill="url(#{color})" stroke="white" stroke-width="1.4"',
                cx=(x for x, _ in coords), cy=(y for _, y in coords),
                r=(num(7.5 + P[i][2]) for P, _ in frames),
                opacity=(num(t if front else .32 * (1 - t)) for t in weight)))
    parts.append('''<g fill="#20354b">
<text x="458" y="71" font-size="13" letter-spacing="2.3" font-weight="600" fill="#506883">THOMSON PROBLEM</text>
<text x="456" y="119" font-size="31" font-weight="700" letter-spacing="-.7">25 points on the sphere</text>
<text x="458" y="155" font-size="18">68 edges and 45 faces</text>
<path d="M458 179H829 M458 314H829" fill="none" stroke="#d1dce7"/>
<circle cx="467" cy="212" r="6.8" fill="url(#green)"/>
<circle cx="467" cy="247" r="6.8" fill="url(#blue)"/>
<path d="M460 276L474 274V288L460 290Z" fill="#f1bc64" stroke="#ba6810" stroke-width="1.6"/>
<g font-size="16"><text x="488" y="218">5 points in the mirror plane</text>
<text x="488" y="253">10 reflected pairs</text>
<text x="488" y="288">1 quadrilateral among 44 triangles</text></g>
<text x="458" y="349" font-size="13" letter-spacing="1.7" fill="#506883">MINIMUM ENERGY</text>
<text x="456" y="383" font-size="25" font-family="DejaVu Serif,Georgia,serif">243.8127602987657…</text>
</g></svg>''')
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    (HERE / "thomson-25-minimizer.svg").write_text(render(), encoding="utf-8")
