# The minimizing configuration

![A rotating view of the 25-point minimizer](thomson-25-minimizer.svg)

The green points lie in the mirror plane. The blue points form ten reflected pairs. The gold face has vertices 0, 21, 11 and 22 in cyclic order. Its diagonals are exchanged by reflection. Neither is an edge of the hull.

![Two choices of diagonal on the gold face](hull.png)

[make_svg.py](make_svg.py) reads the [Cartesian coordinates](../Certificates/Reference/points.txt) and [facet list](../Certificates/Reference/faces.txt). It checks the incidences and supporting planes numerically before drawing the hull. The rotation is a change of viewing angle. The SVG contains no JavaScript and starts with a static view of the quadrilateral.

To regenerate the SVG from the repository root, use `python3 Visualization/make_svg.py`. Only the Python standard library is needed. The optional [figure for the paper](figure.py) uses ReportLab and Poppler's `pdftoppm`. Generate it with `python3 Visualization/figure.py`.

The [reference certificate](../Certificates/Verifier/local/check.py) proves the symmetry and face statements for the exact minimizing orbit.
