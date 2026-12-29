#!/usr/bin/env python3
"""Writes thomson-25-minimizer.svg: the minimizer for 25 points, rotating about the axis perpendicular to its plane
of symmetry.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. It shows the configuration `X p₀` of `Showcase.lean` with the
decimal numbers rounded to fifteen places, which agrees with the minimizer up to 10^-14. The only symmetry of the
configuration besides the identity is the reflection in the plane z = 0, which is the plane of the equator of the
picture. No rotation maps the configuration to itself, so the animation stores a full turn. Between the stored
positions the browser interpolates. The program uses the standard library of Python only. It follows the program
of the same name in the repository for 16 points.
"""
import itertools
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
P = [-1.441324970113993, 2.273630024670285, 1.196052356973206, 0.332210275241128,
     -0.738982130308899, -0.408559550996843, -1.186132317149816, -2.478861659645614,
     1.836695527884890, -1.300972388065767, 0.201586174145921, -0.943705050189522,
     0.111450883120436, 0.219836636268034, -0.056730265086506, -2.527730609813113,
     0.580745560466337, -0.463895579956559, -0.390745080594961, 0.402955737656736,
     0.300564490527471, 0.389369559114426, 1.101497791753151, 0.920048931752072]     # the numbers `p₀` of Showcase.lean, rounded to fifteen places


def direction(x, y, z):
    """The point `direction x y z` of Showcase.lean."""
    r = math.sqrt(x * x + y * y + z * z)
    return (x / r, y / r, z / r)


X0 = [                                   # the family `X` of Showcase.lean
    direction(P[0], P[1], -1), direction(P[2], P[3], -1), direction(1, 0, 0),
    direction(P[4], P[5], 1), direction(P[6], P[7], 1), direction(P[8], P[9], 1),
    direction(P[10], P[11], -1), direction(P[10], P[11], 1), direction(P[12], 1, 0),
    direction(P[6], P[7], -1), direction(P[13], P[14], -1), direction(P[15], P[16], 1),
    direction(P[8], P[9], -1), direction(-1, P[17], 0), direction(P[18], P[19], 1),
    direction(P[20], -1, 0), direction(P[4], P[5], -1), direction(P[21], P[22], -1),
    direction(P[2], P[3], 1), direction(P[18], P[19], -1), direction(P[21], P[22], 1),
    direction(P[15], P[16], -1), direction(P[0], P[1], 1), direction(1, P[23], 0),
    direction(P[13], P[14], 1),
]
ENERGY = "243.813"                       # the minimal energy, rounded
N = len(X0)
assert N == 25
PLANE = [2, 8, 13, 15, 23]               # the five points in the plane of symmetry
LOW = [0, 22, 4, 9, 5, 12, 11, 21]       # four pairs of mirror images at the heights ±0.342 to ±0.406
MIDDLE = [1, 18, 3, 16, 6, 7, 17, 20]    # four pairs of mirror images at the heights ±0.627 to ±0.764
HIGH = [14, 19, 10, 24]                  # two pairs of mirror images at the heights ±0.872 and ±0.975
GROUPS = [HIGH, MIDDLE, LOW, PLANE]
assert sorted(HIGH + MIDDLE + LOW + PLANE) == list(range(N))
# the energy of these points is the minimal energy of the theorem, up to the rounding
assert abs(sum(1 / math.dist(p, q) for p, q in itertools.combinations(X0, 2)) - 243.81276029876574) < 1e-9


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


# the reflection in the plane z = 0 maps the configuration to itself: it fixes the five points of the plane and
# exchanges the two points of each pair
for i in PLANE:
    assert X0[i][2] == 0
for group, low, high in ((LOW, 0.342, 0.406), (MIDDLE, 0.627, 0.764), (HIGH, 0.872, 0.975)):
    for i, j in zip(group[::2], group[1::2]):
        assert math.dist(X0[i], (X0[j][0], X0[j][1], -X0[j][2])) < 1e-12
        assert low - 0.0005 < abs(X0[i][2]) < high + 0.0005


def vertices(theta):
    """The 25 points after a rotation by `theta` about the axis perpendicular to the plane of symmetry."""
    c, s = math.cos(theta), math.sin(theta)
    return [(c * x - s * y, s * x + c * y, z) for x, y, z in X0]


def outward(face):
    """The corners of a face, given in cyclic order, in the order that is counterclockwise from outside."""
    a, b, c = (X0[i] for i in face[:3])
    nrm = unit(cross(sub(b, a), sub(c, a)))
    side = [dot(nrm, sub(X0[q], a)) for q in range(N) if q not in face]
    assert all(abs(dot(nrm, sub(X0[q], a))) < 1e-12 for q in face)
    assert all(x < -0.09 for x in side) or all(x > 0.09 for x in side), "not a face of the convex hull"
    return tuple(face) if side[0] < 0 else tuple(reversed(face))


# the 44 triangles and the quadrilateral of the convex hull: the list `triangles` and the four corners in `IsPolyhedron` of Showcase.lean
TRIANGLES = [
    (0, 8, 17), (0, 8, 22), (0, 17, 19), (0, 19, 21), (1, 2, 12), (1, 2, 23), (1, 10, 12), (1, 10, 17),
    (1, 17, 23), (2, 5, 12), (2, 5, 18), (2, 18, 23), (3, 4, 7), (3, 4, 13), (3, 7, 24), (3, 11, 13),
    (3, 11, 14), (3, 14, 24), (4, 7, 15), (4, 9, 13), (4, 9, 15), (5, 7, 15), (5, 7, 24), (5, 12, 15),
    (5, 18, 24), (6, 9, 15), (6, 9, 16), (6, 10, 12), (6, 10, 16), (6, 12, 15), (8, 17, 23), (8, 20, 22),
    (8, 20, 23), (9, 13, 16), (10, 16, 19), (10, 17, 19), (11, 13, 21), (11, 14, 22), (13, 16, 21), (14, 20, 22),
    (14, 20, 24), (16, 19, 21), (18, 20, 23), (18, 20, 24),
]
QUADRILATERAL = (0, 21, 11, 22)          # in cyclic order: a trapezoid, two sides of which are parallel to the axis
assert len(TRIANGLES) == 44
FACES = [outward(f) for f in TRIANGLES + [QUADRILATERAL]]

# the 68 edges, the list `edges` of Showcase.lean. Every edge has a face on both sides, so the faces close up
SIDES = [(f[k], f[(k + 1) % len(f)]) for f in FACES for k in range(len(f))]
assert len(SIDES) == len(set(SIDES)) and all((b, a) in SIDES for a, b in SIDES)
EDGES = sorted({tuple(sorted(e)) for e in SIDES})
assert len(EDGES) == 68 and N - len(EDGES) + len(FACES) == 2
# the edges are the pairs of points at a distance of less than 0.912, every other pair has a distance of more than
# 1.003: fourteen points have five neighbours, and the other eleven have six
assert all((math.dist(X0[i], X0[j]) < 0.912) == ((i, j) in EDGES) and not 0.912 < math.dist(X0[i], X0[j]) < 1.003
           for i, j in itertools.combinations(range(N), 2))
DEGREE = [sum(1 for e in EDGES if v in e) for v in range(N)]
assert sorted(DEGREE) == [5] * 14 + [6] * 11

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 160              # the centre and the radius of the sphere in the picture
DIST = 6.0                               # the distance of the camera from the centre
ELEV = math.radians(19)                  # its elevation
START = math.radians(14)                 # the rotation of the first picture
BALL = 0.058                             # the radius of a point, in units of the sphere
STEPS = 60                               # stored positions of a full turn: every 6 degrees
DUR = "42s"                              # the time of a full turn

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN, ORANGE, VIOLET = "#2a78d6", "#149a6b", "#d6842d", "#8a5cc2"
EDGE, FACE, TINT, RIM = "#6f6e68", "#6a7f9e", "#8794a8", "#5b6b84"
COLOR = {i: color for color, group in zip((ORANGE, GREEN, BLUE, VIOLET), GROUPS) for i in group}
GRAD = {BLUE: "b", GREEN: "g", ORANGE: "o", VIOLET: "v"}

FOCAL = RAD * math.sqrt(DIST * DIST - 1)                     # the sphere has the radius RAD
CAM = (math.cos(ELEV), 0.0, math.sin(ELEV))                  # the direction to the camera
RIGHT = (0.0, 1.0, 0.0)
UPV = (-math.sin(ELEV), 0.0, math.cos(ELEV))
LIGHT = (0.45, -0.55, 0.70)                                  # the direction to the light
LIGHT = tuple(c / math.sqrt(sum(x * x for x in LIGHT)) for c in LIGHT)


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def project(p):
    """The place of a point in the picture, and the scale of lengths at this point."""
    s = FOCAL / (DIST - dot(p, CAM))
    return CX + s * dot(p, RIGHT), CY - s * dot(p, UPV), s


def frame(theta):
    """Everything that the picture shows for one rotation."""
    pts = vertices(theta)
    eye = tuple(DIST * c for c in CAM)
    xy = [project(p) for p in pts]
    # a point is in front if it lies on the side of the sphere that the camera sees
    front = [smooth(dot(p, CAM) - 1 / DIST, -0.035, 0.035) for p in pts]
    facing, shade = [], []
    for f in FACES:
        a, b, c = f[:3]
        n = unit(cross(sub(pts[b], pts[a]), sub(pts[c], pts[a])))
        assert all(dot(n, sub(q, pts[a])) < 1e-9 for q in pts), "the faces are not the convex hull"
        centre = tuple(sum(pts[i][k] for i in f) / len(f) for k in range(3))
        facing.append(dot(n, unit(sub(eye, centre))))
        shade.append(max(0.0, dot(n, LIGHT)))
    return pts, xy, front, facing, shade


FRAMES = [frame(START + j * (2 * math.pi) / STEPS) for j in range(STEPS + 1)]


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def animate(attr, values):
    """An attribute with its first value, and the animation if the value changes."""
    if all(v == values[0] for v in values):
        return f' {attr}="{values[0]}"', ""
    return (f' {attr}="{values[0]}"',
            f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>')


def element(tag, static, animated):
    attrs, anims = "", ""
    for attr, values in animated:
        a, b = animate(attr, values)
        attrs += a
        anims += b
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def faces():
    out = []
    for f, corners in enumerate(FACES):
        pts = [" ".join(f"{num(fr[1][i][0])},{num(fr[1][i][1])}" for i in corners) for fr in FRAMES]
        # a face that looks at the camera is shaded by the light, a face on the far side is faint
        op = [num(0.035 + smooth(fr[3][f], -0.04, 0.04) * (0.025 + 0.095 * fr[4][f]), 3) for fr in FRAMES]
        out.append(element("polygon", "", [("points", pts), ("fill-opacity", op)]))
    return out


def edges():
    out = []
    adjacent = {}
    for f, corners in enumerate(FACES):
        for i in range(len(corners)):
            adjacent.setdefault(frozenset((corners[i], corners[(i + 1) % len(corners)])), []).append(f)
    for a, b in EDGES:
        fa = adjacent[frozenset((a, b))]
        assert len(fa) == 2
        ds, ops = [], []
        for pts, xy, front, facing, shade in FRAMES:
            (x1, y1, s1), (x2, y2, s2) = xy[a], xy[b]
            # the edge ends at the surfaces of its two points
            length = math.hypot(x2 - x1, y2 - y1)
            ux, uy = (x2 - x1) / length, (y2 - y1) / length
            t1, t2 = BALL * s1 * 0.92, BALL * s2 * 0.92
            ds.append(f"M{num(x1 + ux * t1)} {num(y1 + uy * t1)}L{num(x2 - ux * t2)} {num(y2 - uy * t2)}")
            # an edge is in front if one of its two faces looks at the camera
            vis = smooth(max(facing[fa[0]], facing[fa[1]]), -0.04, 0.04)
            ops.append(num(0.22 + 0.7 * vis, 2))
        out.append(element("path", "", [("d", ds), ("stroke-opacity", ops)]))
    return out


def points(layer):
    """The points of the far side (`layer` 0) or of the near side (`layer` 1).

    A point of the far side is drawn in a paler colour, as if seen through haze, and it is opaque. While
    a point passes the outline of the sphere, its near copy fades in over its far copy."""
    out = []
    for i in range(N):
        near = [fr[2][i] for fr in FRAMES]
        if layer:
            op = [num(v, 2) for v in near]
        else:
            op = ["1" if v < 0.98 else "0" for v in near]
        if all(v == "0" for v in op):
            continue
        cx = [num(fr[1][i][0]) for fr in FRAMES]
        cy = [num(fr[1][i][1]) for fr in FRAMES]
        r = [num(BALL * fr[1][i][2], 2) for fr in FRAMES]
        grad = GRAD[COLOR[i]] + ("" if layer else "f")
        out.append(element("circle", f' fill="url(#{grad})"', [("cx", cx), ("cy", cy), ("r", r), ("opacity", op)]))
    return out


HAZE = "#e7e8ea"                         # the colour towards which the far side fades


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def check_loop():
    """After a full turn the picture is the first picture."""
    first, last = FRAMES[0], FRAMES[-1]
    tol = 1e-6
    assert all(abs(u - v) < tol for i in range(N) for u, v in zip(last[1][i], first[1][i]))
    for k in (2, 3, 4):
        assert all(abs(u - v) < tol for u, v in zip(last[k], first[k]))


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 25 points: a polyhedron with 44 triangles and one quadrilateral</title>',
        '<desc id="d">Twenty-five points on the unit sphere, rotating about the axis perpendicular to their plane of '
        'symmetry: five points in this plane and ten pairs of mirror images above and below it. '
        f'Its Coulomb energy {ENERGY} is the minimum for 25 points.</desc>',
        "<defs>",
        gradient("b", BLUE), gradient("g", GREEN), gradient("o", ORANGE), gradient("v", VIOLET),
        gradient("bf", BLUE, 0.52), gradient("gf", GREEN, 0.52), gradient("of", ORANGE, 0.52),
        gradient("vf", VIOLET, 0.52),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".13"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".34"/></radialGradient>',
        '<radialGradient id="shine"><stop offset="0" stop-color="#fff" stop-opacity=".75"/>'
        '<stop offset=".5" stop-color="#fff" stop-opacity=".22"/>'
        '<stop offset="1" stop-color="#fff" stop-opacity="0"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 25}" rx="{round(RAD * 0.8)}" ry="14" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        "<g>", *points(0), "</g>",
        f'<g fill="{FACE}">', *faces(), "</g>",
        f'<g fill="none" stroke="{EDGE}" stroke-width="1.4" stroke-linecap="round">',
        *edges(), "</g>",
        "<g>", *points(1), "</g>",
        f'<ellipse cx="{CX - 64}" cy="{CY - 86}" rx="54" ry="29" transform="rotate(-38 {CX - 64} {CY - 86})" '
        'fill="url(#shine)"/>',
        # the text, in the manner of the page lukasliehr.github.io/energy-minimization
        f'<text x="{TX}" y="80" font-size="13" fill="{MUTED}">Thomson problem for 25 points</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="112">Polyhedron with 44</tspan><tspan x="{TX}" y="140">triangles and one</tspan><tspan x="{TX}" y="168">quadrilateral</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(204, ORANGE, "Two pairs, heights ±0.872 and ±0.975"),
        legend(230, GREEN, "Four pairs, heights ±0.627 to ±0.764"),
        legend(256, BLUE, "Four pairs, heights ±0.342 to ±0.406"),
        legend(282, VIOLET, "Five points in the plane of symmetry"),
        "</g>",
        f'<line x1="{TX}" y1="308" x2="{W - 44}" y2="308" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="336" font-size="12" fill="{MUTED}">Minimal Coulomb energy</text>',
        f'<text x="{TX}" y="370" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{ENERGY}</text>',
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "thomson-25-minimizer.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
