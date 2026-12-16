# A three-cap certificate and four-connectivity

## Result and dependencies

Let $P$ consist of 25 unit vectors with energy at most $U=243.8127603$, separation at least $0.58$ and support function at least $0.795$ in every direction. Then the convex hull has no vertex of degree three. Every triangulation of its facets by diagonals is a four-connected triangulation of the sphere.

For the application to a global minimizer, [the local reference](../local/README.md) supplies the energy upper bound, [the pair calculation](../marked/README.md) supplies separation using stationarity, and [the covering calculation](../fan/cover.py) supplies the support bound. These are separate from the test below. This proof uses neither the stronger nonedge estimate nor stationarity directly.

Run `python3 valence/check.py` from the directory above this one. It uses standard-library rational arithmetic and imports polynomial routines from `fan/cover.py`. The eight tests take 73 terminal intervals in total. The numerical search in `search.py` is optional and its output is not read.

## Geometry at a trivalent hull vertex

The support bound puts the origin strictly inside the hull. Every point is an exposed vertex by strict convexity. For a face $F$ let $n_F$ be its outward unit normal and $h_F$ its plane height. Its vertices lie on a circle of radius $\sqrt{1-h_F^2}$. Consequently

$$ .795\le h_F\le \sqrt{1-.58^2/4}<.958,\qquad
 |x-y|\le 2\sqrt{1-.795^2}<1.214\quad(x,y\in F). $$

Suppose $O$ is trivalent. Write $A_1,A_2,A_3$ for its neighbours, $r_i=|O-A_i|$, and $F_1,F_2,F_3$ for its incident faces. We need the actual facets here, including any polygons.

Project every other point $y$ stereographically to $O^\perp$ by
$v(y)=(y-(O\cdot y)O)/(1-O\cdot y)$. For a face through $O$ write
$n_F=h_F O+\sqrt{1-h_F^2}\,u_F$. The supporting half-plane becomes
$u_F\cdot v(y)\le b_F=h_F/\sqrt{1-h_F^2}$.
The projected convex hull is the triangle with corners $v(A_i)$ and these three sides. Indeed each supporting line of the projected set meeting at least two projected points pulls back to a supporting plane containing $O$ and those points. The converse follows by the same calculation. Its corners correspond to hull edges through $O$. Its interior contains zero since each $b_F>0$.

For any of the other 21 points $y$, some corner satisfies
$v(y)\cdot v(A_i)\ge |v(y)|^2$ by convexity. Rearrangement gives
$|O-y|^2\ge |O-A_i|^2+|A_i-y|^2$. Thus $|O-y|\ge\sqrt2\, .58>.82$.

At each corner-face incidence let $\beta_{iF}$ be the angle between $v(A_i)$ and $u_F$. Then

$$ \cos\beta_{iF}=a_i b_F,\quad a_i=r_i/\sqrt{4-r_i^2},\quad
 \cos^2\beta_{iF}\ge\frac{.795^2/(1-.795^2)}{4/.58^2-1}>.15>\cos^2(3\pi/8). $$

All six angles are nonnegative and below $3\pi/8$. The exterior angle $\omega_i$ between the two side normals is at most their sum at this corner. The three exterior angles sum to $2\pi$, so each is larger than $\pi/2$. In particular, for two distinct faces

$$ .26< 2(.795)^2-1\le n_F\cdot n_G
 =h_F h_G+\sqrt{(1-h_F^2)(1-h_G^2)}\cos\omega_i
 \le h_F h_G<.92 . $$

Concavity and monotonicity of cosine on $[0,\pi/2]$ give the crucial aggregate constraint

$$ \sum_{i\in F} a_i b_F\le 6\cos(2\pi/6)=3. \tag{1} $$

Here and below the incidence sum runs over the six pairs $(i,F)$ for which $A_i$ is on $F$. No classification of neighbouring polygons is needed.

## Completing squares in the direction of all three empty caps

Write $P_l$ for Legendre polynomials with $P_l(1)=1$ and $\Phi_l$ for the unit feature vectors from the spherical harmonic addition theorem, so their inner products are $P_l(x\cdot y)$. The exact lists $m,e,q,z$ in the checker specify the Legendre coefficients of $M,L,Q$ and a scalar $z$, with $e_0=0$. The first three tests give

$$
 M(1-r^2/2)\le 1/r\quad(.58\le r\le2),\quad
 1/r+L(1-r^2/2)\ge z\quad(.82\le r\le2),\quad Q(t)\ge0\quad(-1\le t\le .958).
$$

Write $(h-t)Q(t)=\sum_l u_l(h)P_l(t)$, with missing coefficients zero. Each $u_l$ is affine in $h$. For each $l>0$ with $m_l>0$, set
$V_l=\sum_{y\ne O}\Phi_l(y)$ and

$$ J_l=e_l\Phi_l(O)+\sum_F u_l(h_F)\Phi_l(n_F). $$

Use $m_l\|V_l\|^2/2\ge J_l\cdot V_l-\|J_l\|^2/(2m_l)$ on the 24 unmarked points. Zero $m_l$ have zero shift. Every face term from $J_l\cdot V_l$ summed in $l$ contributes at least $-24u_0(h_F)$, since $n_F\cdot y\le h_F$ for **every** $y$. This is why a nonnegative polynomial multiplied by the facet slack works with continuously varying normals. Use the second test above on the 21 points other than $O,A_1,A_2,A_3$.

Define the functions below, omitting zero denominators in sums over $l>0$.

$$
\begin{aligned}
B&=276m_0-12\sum_{l>0}m_l-\sum_{l>0}\frac{e_l^2}{2m_l}+21z-U,\\
A(r)&=B/3+1/r+L(1-r^2/2),\\
D(h)&=-24u_0(h)-\sum_{l>0}\frac{u_l(h)}{m_l}
   \left[e_lP_l(h)+u_l(h)/2\right],\\
W(h,v,t)&=-\sum_{l>0}u_l(h)u_l(v)P_l(t)/m_l .
\end{aligned}
$$

Expanding the squares gives

$$ E-U\ge\sum_i A(r_i)+\sum_F D(h_F)+\sum_{F<G} W(h_F,h_G,n_F\cdot n_G). $$

Put $W_0(h)=-.0035-.032(h-.795)$. The next three tests give
$W(h,v,t)\ge (W_0(h)+W_0(v))/2$ throughout the required range. For each fixed $t\in[.26,.92]$, the difference is affine separately in $h,v\in[.795,.958]$, so checking the four corners, three by symmetry, suffices.

## Converting the angular constraint to two one-variable tests

Use $k=.2$, $p=.6325$, $c=.4$. The last two tests give

$$
\begin{aligned}
 A(r)+c\left[(2pa-a^2-p^2)/k-1\right]&\ge -.6276, & a&=r/\sqrt{4-r^2},\\
 D(h)+W_0(h)+c(2pb-kb^2)&\ge .6278, & b&=h/\sqrt{1-h^2}.
\end{aligned}
$$

These hold on $[.58,1.214]$ and $[.795,.958]$, respectively. Clearing positive denominators leaves $P+S\sqrt V$ with $S,V\ge0$. On each interval the checker proves either $P\ge0$ or $S^2V-P^2\ge0$ by rational Bernstein coefficients. The same convex-hull property of Bernstein coefficients checks the other six tests.

For each incidence, the sum of the two corrections is $c(2ab-1)-c(a+kb-p)^2/k$. Averaging with weight $1/2$ over all six incidences, their total is nonpositive by (1). The three cross-term bounds contribute $\sum_F W_0(h_F)$. Hence $E\ge U+3(.6278-.6276)=243.8133603$, a contradiction.

## No separating triangle

Triangulate each polygonal facet arbitrarily without new vertices and project radially. The resulting 69 edges have chords at most $1.214$, and every face has planar circumradius below $.607$. We prove that every triangular cycle is facial.

First, the spherical area of each face exceeds $.135$. Write $a\le b\le c$ for its chord lengths in this paragraph, $R$ for the plane circumradius and $K$ for the plane area. Every plane angle is at least $\alpha=\arcsin(.58/(2R))$. The product of their sines is minimized at $(\alpha,\alpha,\pi-2\alpha)$ by concavity of log sine on the angle simplex. Thus
$K\ge (.58)^2\sin(2\alpha)/2>.141$ by evaluating the two endpoints $\arcsin(.58/1.214)\le\alpha\le\pi/3$. For the spherical area $S$, the solid angle formula gives

$$ 2\sin(S/2)=\frac{\sqrt{1-R^2}\,K}
 {\sqrt{(1-a^2/4)(1-b^2/4)(1-c^2/4)}} . $$

For example, the formula follows by using the determinant and the sum of one and the three pairwise inner products as the sine and cosine numerators of the half solid angle, then squaring and adding. The determinant has magnitude $2\sqrt{1-R^2}\,K$. For $c\ge .85$, use $h\ge.795$, $a,b\ge.58$ and $K>.141$ on the right, obtaining more than $.135$. For $c<.85$, the largest planar angle is in $[\pi/3,2\pi/3]$ by the cosine rule, so $R\le.85/\sqrt3$ and the same lower bound follows even with only $a,b,c\ge.58$.

Second, every triangular cycle bounds a small spherical triangle of area less than $.945$. Its vertex products are at least $t=1-1.214^2/2$. Its determinant in absolute value is at most $(1-t)\sqrt{1+2t}$. Indeed the Gram matrix has largest eigenvalue at least $1+2t$ by the vector of ones, and the product of the other two is at most the square of their average. The resulting bound is decreasing in the largest eigenvalue above 1. The denominator in the half-angle formula is at least $1+3t$. Thus $S\le 2\arctan x<.945$ with $x=(1-t)\sqrt{1+2t}/(1+3t)$, using $\arctan x\le x-x^3/3+x^5/5$. All numerical comparisons here reduce to squaring rational inequalities. A triangular cycle is nondegenerate since the sides are shorter arcs and cannot cover a great circle.

If the smaller disk has $j$ interior vertices it has $2j+1$ triangular faces by Euler, so $j\le2$. For $j=1$ the interior degree is at most three. For $j=2$ the six edges other than the three boundary edges contribute at most seven to the sum of interior degrees. Both contradict the proved minimum degree four. Hence $j=0$. In a simple sphere triangulation a minimal three-vertex separator must be a triangle. Indeed each of the three vertices has neighbours in both separated components by minimality, and the neighbour cycle must be cut in at least two places by the other two vertices. They are thus all adjacent. A facial triangle cannot separate, since the nonboundary vertices of a triangulated disk with triangular boundary form a connected graph whenever nonempty (follow the face adjacency paths across interior edges). The triangulation is already three-connected as a simple sphere triangulation. This proves four-connectivity.
