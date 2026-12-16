# Joint geometric restrictions for 25 points

Run `python joint/check.py` from the project directory after `python marked/check.py`. The hypotheses are stationarity on the unit sphere, distinct points, \(E\le U=243.812760299\), and the [marked-pair conclusions](../marked/README.md). Use any triangulation of the boundary of the convex hull. Every edge of the hull belongs to it.

| Graph distance at least | Strict lower bound on chord |
|---:|---:|
| 1 | .5838 |
| 2 | .925 |
| 3 | 1.20 |
| 4 | 1.50 |
| 5 | 1.75 |

The first two rows are inputs. For a nonedge with only one common neighbor the squared chord exceeds .88. For **any three distinct points** the sum of the three squared chords exceeds 1.29. In particular two short edges at a vertex force a lower bound on the opposite side.

Under the additional [two-ring conclusions](../census/README.md), graph distance never exceeds five. If two vertices were at distance at least six, their closed balls of graph radius two would be disjoint, with no edge between them. Each ball contains at least \(1+4+6=11\) vertices. The at most three remaining vertices would separate the graph, contrary to four-connectivity.

## 1. A four-point obstruction

Write \(m=.3408<.5838^2\), \(n=.8556<.925^2\). In this section lower-case length variables are **squared** chords. Suppose \(X,Y\) have no common neighbor, are nonadjacent, and

\[
 D=|X-Y|^2\le D_0=1.44.
\]

Choose \(Z\ne X,Y\) maximizing \((X+Y)\cdot Z\) among the other points. This value is at least \((X+Y)\cdot X\), since otherwise the segment would be exposed. Interchange the endpoints if necessary and put

\[
 x=|X-Z|^2\le s=|Y-Z|^2,\qquad x+s\le D.
\]

Since \(D_0<2n\), \(XZ\) is an exposed edge and \(YZ\) is a nonedge. Thus \(s\ge n\). We will find a fourth point \(Q\), with \(y=|Y-Q|^2,z=|Z-Q|^2,t=|X-Q|^2\), for which

\[
 x+y+z\le1.083,\qquad .90\le s,t\le1.11,\qquad 1.31\le D\le1.44. \tag{1}
\]

The next section excludes this whole region without any subdivision in six dimensions.

### Opposite witnesses

Use coordinates
\[
 Y=(p,q,0),\quad Z=(p,-q,0),\quad
 p=\sqrt{1-s/4},\quad q=\sqrt{s}/2,
\]
\[
 X=(u,v,w),\quad u=(4-x-D)/(4p),\quad v=(x-D)/(4q)=-q-k,
 \quad k=(D-x-s)/(4q)\ge0 .
\]

The checker verifies \(1-u^2-v^2>0\), and we choose the third axis with \(w>0\). For a point \((a,b,c)\) with \(c=0\), necessarily \(a<p\) unless it is \(Y\) or \(Z\). Indeed, on the arc \(a\ge p\) the larger endpoint product \(pa+q\sqrt{1-a^2}\) is at least \(p>1-m/2\), by concavity and \(s\le D_0-m\).

A plane through \(Y,Z\) would expose the nonedge if there were a real \(\beta\) with \(a+\beta c<p\) for all other points. Failure implies a point \(P\) with \(c_P>0\) and a point \(Q\) with \(c_Q<0\) such that

\[
 \tau=(p-a_P)/c_P\ \le\ \alpha=(a_Q-p)/|c_Q|.
\]

This allows \(P=X\). Put \(L=(b_P+q)/c_P\). Substitution into \(|P|=1\) and the chord formula gives

\[
 |Y-P|^2=\frac{4(q^2+\tau^2)}{1+\tau^2+L^2},\qquad
 |L|\le J(\tau)=\sqrt{\frac{s-m+(4-m)\tau^2}{m}} .
\]

The maximizing property \((X+Y)\cdot(P-Z)\le0\) gives
\[
 w\le(u+p)\tau+k L.
\]
The checker verifies \(w>kJ(0)\) and \(u+p>k\sqrt{(4-m)/m}\). Because \(J(\tau)\le J(0)+|\tau|\sqrt{(4-m)/m}\), the last inequality for \(w\) is impossible for \(\tau\le0\). Hence

\[
 0<\tau\le\alpha,\qquad w\le (u+p)\alpha+kJ(\alpha). \tag{2}
\]

### Two-variable check

Write \(Q=(a,b,-c)\), \(c>0\), \(\ell=y+z\), \(f=s-\ell\). Then
\[
 a=(4-\ell)/(4p)=p+f/(4p),\quad
 b=(z-y)/(4q),\quad \alpha=f/(4pc).
\]

Thus \(2m\le\ell<s\). In particular \(y,z\le D_0-2m<n\), so \(X,Z,Q,Y\) is a three-edge path. For any lower bound \(\ell_0\) on \(\ell\) with \(\ell_0\ge 2m\) we have

\[
 c^2\ge C(\ell_0)=1-\frac{(4-\ell_0)^2}{16p^2}
                      -\frac{(\ell_0-2m)^2}{4s}.
\]

Indeed \(|z-y|\le\ell-2m\) and \(C\) is increasing on \([2m,s]\) by differentiation. When \(C(\ell_0)>0\), the right side of (2) can only increase if we replace \(\alpha\) by \((s-\ell_0)/(4p\sqrt{C(\ell_0)})\).

For fixed \(x,s\) it suffices to check a contradiction at \(D=D_0\). As \(D\) increases from \(x+s\), \(w^2\) decreases, since \(\partial_D w^2=u/(2p)+v/(2q)\le0\). Both inequalities used to rule out nonpositive \(\tau\) become harder. Also for any fixed \(a_0\ge0\),
\[
 \partial_D[(u+p)a_0+kJ(a_0)]=J(a_0)/(4q)-a_0/(4p)\ge0
\]
because \(p>q\) and \(J(a_0)\ge a_0\).

[geometry.py](geometry.py) uses 80-bit Arb enclosures on rectangles covering \(m\le x, n\le s, x+s\le D_0\). On \(s\le.97\) it takes \(\ell_0=2m\). On \(s\ge.97\), under the contrary hypothesis \(x+\ell\ge1.083\), it takes \(\ell_0=\max(2m,1.083-x_{\max})\). On each rectangle it verifies the preliminary strict bounds above, \(C(\ell_0)>0\), and the strict reverse of (2) with the enlarged right side. This rules out the first region and the contrary hypothesis in the second, giving \(s>.97\) and \(x+y+z<1.083\).

### The last diagonal

Let \(e=D-x-s\). Directly using (2) in
\(t=2-2ua-2vb+2wc\) gives

\[
 t\le D-y-e/2+\frac{e}{\sqrt s}\big(b+cJ(\alpha)\big).
\]

On substitution
\[
 4m c^2J(\alpha)^2=ms+\ell(\ell-2m)-(s-m)(z-y)^2/s.
\]
Use \(\sqrt{1+v}\le1+v/2\) for \(v\ge0\) after dropping the last nonpositive term. Together with \(b\le(\ell-2m)/(2\sqrt s)\), this yields
\[
 t\le D-y+e\,\frac{\ell^2-4m^2}{4ms}<1.11,
\]
by \(\ell\le1.083-m,\ e\le D_0-m-.97\). Also \(t+y\ge x+s\) by the choice of \(Z\), so \(t>.90\). The other bounds in (1) follow from \(x+s\le D\), proving the claim.

## 2. Derivatives of the Legendre squares

This calculation works for any prescribed collection of marked points \(X_i\). Write \(M\) for the number of unmarked points and \(T_{ij}=X_i\cdot X_j\). For each mark select a list of other marks \(N_i\) and put
\[
 v_i=\sum_{j\in N_i}(X_j-T_{ij}X_i),\quad
 V_{ij}=v_i\cdot X_j,\quad W_{ij}=v_i\cdot v_j.
\]
The lists will be the neighbors in the marked path, or in a marked triangle.

Take \(h=\sum h_lP_l\) as in the [marked-pair proof](../marked/README.md). For \(l>0\) use the shift
\[
 q_l=\sum_i\big(e_{li}\Phi_l(X_i)+f_{li}D_{v_i}\Phi_l(X_i)\big),
\]
where \(D_{v_i}\) is the directional derivative on the sphere and
\(\Phi_l(X)\cdot\Phi_l(Y)=P_l(X\cdot Y)\).
For each mark add its force equation dotted with \(c_i v_i\). A single unmarked point \(Z\) contributes, for each \(i\), at \(r=|X_i-Z|\), \(u=1-r^2/2\),

\[
 r^{-1}+\sum_l e_{li}P_l(u)
 +(v_i\cdot Z)\left(c_i r^{-3}+\sum_l f_{li}P'_l(u)\right).
\]

[energy.py](energy.py) bounds this from below by the supplied \(y_i\). For \(|v_i|\le b_i\), use \(|v_i\cdot Z|\le b_i\sqrt{1-u^2}\). With
\(R=1+r(\sum_l e_{li}P_l(u)-y_i)\) and
\(L=c_i+r^3\sum_l f_{li}P'_l(u)\) check \(R>0\) and
\(r^4R^2-b_i^2(1-u^2)L^2>0\) on \([.5838,2]\). Check \(1-rh(u)>0\) on \([0,2]\). Each univariate check uses centered Taylor expansion in a variable of radius one and bounds all nonconstant terms by absolute coefficients. The interval is bisected when needed.

With \(S_{ij}=2-2T_{ij}\), completing the squares and collecting marked interactions gives

\[
 E-U\ge \frac M2((M-1)h_0-\sum_{l>0}h_l)+M\sum_i y_i-U
 +\sum_{i<j}\frac{S_{ij}+c_i V_{ij}+c_j V_{ji}}{S_{ij}^{3/2}}
 -\sum_{l>0}\frac{\|q_l\|^2}{2h_l}. \tag{3}
\]

Differentiating the addition formula in the two arguments separately gives \(\|q_l\|^2\) as the sum over ordered pairs of marks of

\[
 e_{li}e_{lj}P_l(T_{ij})+
 (f_{li}e_{lj}V_{ij}+e_{li}f_{lj}V_{ji}+f_{li}f_{lj}W_{ij})P'_l(T_{ij})
 +f_{li}f_{lj}V_{ij}V_{ji}P''_l(T_{ij}).
\]

The checker verifies \(m>2\max |c_i|\max b_i\). Thus every marked numerator is positive. Substitute the degree-nine Taylor polynomial of \(S^{-3/2}\) at a positive center for that factor. Its tenth derivative is positive on the whole interval between any two positive arguments, so this is a lower bound. Now (3) is bounded below by a rational polynomial in the squared chords. In both `path.json` and `triangle.json` all coefficients are integers scaled by \(2^{48}\). Only \(h\) includes degree zero. Missing higher derivative coefficients are zero.

### The path

Order the marks as \(X,Z,Q,Y\). For the two endpoints \(b_i=.61\) follows from \(x,y\le1.083-2m\) and \(\|v_X\|^2=x-x^2/4\). For both interior vertices \(b_i=.67\), since
\(\|v_Z\|^2=4-t-(2-(x+z)/2)^2\), \(t\ge.90\), \(x+z\le1.083-m\), and the other interior vertex has the same bounds. The Taylor centers for one, two and three steps are \(.6^2,1,1.2^2\).

In [check.py](check.py), substitute
\((x,y,z)=m+(1.083-3m)(X_1,X_2,X_3)\) componentwise, where the three new variables are nonnegative and sum to at most one. Map \(s,t\) affinely from \([0,1]\) onto \([1.11,.90]\) in decreasing order and \(D\) onto \([1.31,1.44]\) in increasing order. Drop positive nonlinear terms. For every negative nonlinear term, bound the monomial from above by one of its factors. Minimize the resulting affine function over the product of the simplex and the three intervals. The result exceeds **.015**, contradicting \(E\le U\) and proving the distance-three bound.

### Any triple

Assume three squared chords sum to at most 1.29 and choose every other marked vertex in each list. Then \(b_i=1.155\) suffices since
\(\|v_i\|^2\le4-m-(2-(1.29-m)/2)^2\). Use Taylor center \(.68^2\) throughout. The analogous simplex substitution with 1.29 gives a polynomial in three nonnegative variables summing to at most one. [triangles.py](triangles.py) verifies that every simplex Bernstein coefficient exceeds .002, a contradiction. For degree \(d\) and index \((i,j,k)\) the contribution of the monomial \(X^aY^bZ^c\) is
\[
 \binom ia\binom jb\binom kc\,a!b!c!\,(d-a-b-c)!/d!,
\]
by the multinomial theorem with fourth coordinate \(1-X-Y-Z\).

## 3. A unique common neighbor

Suppose a nonedge has squared chord \(S\le S_0=.88\). Then \(S\ge n\). The two opposite witnesses of the [nonedge argument](../marked/README.md) satisfy
\[
 \sum_{\rm two}\frac{S-A-B}{|w|}\ge0,\qquad
 w^2=S/4-(S-A-B)/2-(S-A-B)^2/(4(4-S))-(A-B)^2/(4S),
\]
where \(A,B\) are the squared distances from a witness to the endpoints and \(w\) is its third coordinate in the sum and difference frame. Every witness with \(A+B\le S\) is a common neighbor, since each distance squared is at most \(.88-m<n\).

If there is just one common neighbor, one witness has \(A+B\le S\) and the other has one squared distance at least \(n\). For the first one,
\[
 w^2\ge C=(4m-m^2-S_0)/(4-S_0).
\]
Indeed, at fixed \(S\) the same increasing function \(C(\ell_0)\) of Section 1, evaluated with \(s=S,\ \ell_0=2m\), gives \((4m-m^2-S)/(4-S)\), which decreases with \(S\).

For the second, put \(h=A+B-S\ge h_0=n+m-S\) and \(L=2n-S\in[0,S]\). Since \(|A-B|\ge (L-h)_+\),
\[
 \frac{w^2}{h^2}\le
 \frac{S}{4h^2}+\frac1{2h}-\frac1{4(4-S)}-
 \frac{(L-h)_+^2}{4S h^2}.
\]
This decreases in \(h\) on either side of \(L\). For \(h<L\), the coefficients of both \(h^{-2}\) and \(h^{-1}\) are nonnegative. Substitute \(h_0\) and note that \(S+(n-m)^2/S\) increases for \(S\ge n\). With \(H=n+m-S_0\) this gives
\[
 w^2/h^2\le W/H^2,\qquad
 W=(n+m)/2-n/4-(n-m)^2/(4n)-H^2/(4(4-n)).
\]
The rational check \((S_0-2m)^2 W<H^2 C\) contradicts the witness sum.

## 4. Distances four and five

For a pair \(P,Q\) of graph distance at least \(k\), some hull neighbor \(Y\) of \(P\) satisfies \((P+Q)\cdot Y\ge (P+Q)\cdot P\), by the tangent cone argument in [the graph proof](../graphs/README.md). Hence
\[
 |P-Q|^2\ge |P-Y|^2+|Y-Q|^2 .
\]
The graph distance of \(Y,Q\) is at least \(k-1\). This starts the two tests at chords 1.33 and 1.60, using the previously proved bounds and separation.

For any other point, the sum of its graph distances to the two marks is at least \(k\). Therefore the two chords from this point to the marks, in some order, have coordinatewise lower bounds in the following list.

| \(k\) | First possible pair | Second possible pair | Chord band ruled out |
|---:|---|---|---|
| 4 | (.5838, 1.20) | (.925, .925) | [1.33, 1.50] |
| 5 | (.5838, 1.49) | (.925, 1.20) | [1.60, 1.75] |

For \(k=5\) the first bound uses 1.49, weaker than 1.50. [hops.py](hops.py) applies the [marked-pair residual](../marked/README.md) to both rectangles with upper endpoints 2. Symmetry covers the other orders. The file `hops.json` uses the marked-pair units. In each band the two entries of `c` and two rows of `q` specify the opening multiplier and shift coefficients at the lower and upper chord endpoints. Interpolate them **affinely in the dot product**. At each fixed marked length they are constants, so completing the squares and using the stationary identity is unchanged. The resulting polynomials have verified positive signs on the full bands. No angular or geometric sampling enters any of these proofs.

## 5. Numerical impact and search

The optional scripts [derivative.py](search/derivative.py) and [distance.py](search/distance.py) regenerate candidate data with NumPy, SciPy, CVXPY and Clarabel. They write `proposed_*.json` beside themselves, leaving the proof inputs unchanged. In the development environment both generated the checked coefficients. Other solvers or versions may give different answers. Only the independent sign checks are used.

[impact.py](search/impact.py) tests the new constraints in the existing sampled [hinge dual](../graphs/hinge.py) at the same iteration budgets. It uses the two validation domains on a common sample mesh. The restricted score keeps the old coefficients, then a second optimization uses the smaller domain. Both measurements are numerical. Any decrease in the independently refitted score may be ignored by retaining the original coefficients. No validation score alone certifies an exclusion.

In the [five-graph pilot](impact.csv), the old coefficients gave unchanged validation scores to seven decimal places on the smaller domains. Taking the better of these scores and the new fits yielded improvements from zero to .00115. All five scores stayed negative. For graph 430 the retained sampled margin was −.0693907. The stronger intervals therefore leave the difficult energy exclusions open.

From the project directory, optional reproduction commands are

```sh
python joint/search/derivative.py
python joint/search/distance.py
python joint/search/impact.py
```
