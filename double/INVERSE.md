# Recovering two omitted charges

**Theorem.** Choose the two pairs furnished by [the edge comparison](README.md), writing $a_i$ for the retained anchors and $p_i$ for the two omitted labels. A global minimizer is determined up to an orthogonal transformation by the ordered conformal class of its other 23 points, with the anchors specified. This class uses 20 complex coordinates after three retained labels go to $0,1,\infty$. The reduction is global. It does not assert that every class has a stationary completion.

The argument extends the [one-point inverse estimate](../center/OMIT.md). Its new features are a coupled inequality at the two anchors, a centroid estimate retaining the displacements of both missing points under the boost, and a cubic error bound for the boost gradient.

## Trial conditions

Use unit vectors, all chords at least .58, $\|\sum x_i\|\le.017$ and $\lambda_{\max}(X^TX)\le8.54$. Use [the edge inequality](README.md)
$$
 A+.315(H-1/8)\le .45,\qquad
 A=(r_1^3+r_2^3)/2,\qquad H=(h(s_1)+h(s_2))/2
$$
where $h(s)=4/s^4-1/(2s^2)$, $r_i=|a_i-p_i|$, $s_i=|a_i-p_j|$ for $j\ne i$, and require $|p_1-p_2|\ge1.15$. In particular $r_i<.92$ by separation. Define
$$
 V_i=\sum_{j\ne i} r_{ij}^{-1},\quad
 N_i=\sum_{j\ne i}\frac{(x_i-x_j)(x_i-x_j)^T}{r_{ij}^3},\quad
 H_i=\sum_{j\ne i}\frac{\pi_i x_j}{r_{ij}^3},\qquad \pi_i=I-x_ix_i^T .
$$
Here $r_{ij}$ denotes a chord between any two labels. Require at every label
$$
 V_i\le V=20,\qquad \|\pi_i(V_i I+N_i)\|_{\rm op}\le K=26.5,\qquad
 \sum_{j\ne i}r_{ij}^{-3}\le23,\qquad \sum_{j\ne i}r_{ij}^{-4}\le31.2 .
$$
The two anchors must have $H_i=0$. Require $\|H_i\|\le.1$ at the omitted points.

All inequality guards hold strictly at a global minimizer for the chosen labels, by [separation](../marked/README.md), [the moment bounds](../metricplus/README.md), [the pole estimates](../globalplus/RADIAL.md) and stationarity. Run the tests listed in [the edge comparison](README.md) to check the hypotheses and scalar estimates.

## The relative boost

For two trials with the same retained conformal class, apply one orthogonal alignment and use the [common midpoint representation](../center/OMIT.md). The endpoints are $X_+$ and $X_-$, obtained by boosts of rapidities $+t,-t$ in a unit direction $v$ from tuples $Z_+,Z_-$. At the midpoint the 23 retained rows coincide. Write $p_i^+,p_i^-$ for the two versions of missing label $i$ there, $u_i=p_i^+-p_i^-$, $d_i=\|u_i\|$, and $S=2t$. Our quantitative conclusion is
$$
 \boxed{S\le(\|g(X_+)\|+\|g(X_-)\|)/21},\qquad g(X)=\tfrac12\sum_i V_i x_i .
$$
The aligned retained points move by at most $S$ each, and a missing point by at most $14S$. The two endpoint boost gradients vanish for stationary tuples. Hence this suffices for uniqueness.

At the midpoint use $D_z^\pm=\cosh t\pm(v\cdot z)\sinh t$. Under a positive boost of length $s$ a coordinate $\alpha=v\cdot z$ becomes $(\alpha+\tanh s)/(1+\alpha\tanh s)$. For a retained point with endpoint coordinates $x,y$ this gives
$$
 x-y=\tanh S\,(1-xy)\ \ge\ \tanh S\,[1-(x^2+y^2)/2].
$$
The contribution from the 23 retained points to the difference of the two vector sums along $v$ is at least $14.46\tanh S$. The two missing-point sums at the endpoints have lengths at most $\sqrt{4-1.15^2}$ each. Thus $14.46\tanh S\le.034+2\sqrt{4-1.15^2}$ and $t<.12$. The rational test uses $\tanh s\ge s-s^3/3$ for $s\ge0$, by differentiation.

For $t>0$ put $Q_i=-v\cdot u_i/S$. At a missing label the difference of endpoint coordinates is at least
$$
 -S Q_i + (1-e^{-S})[1-(x^2+y^2)/2].
$$
In fact the increase on each of the two half arcs is at least $(1-e^{-2t})(1-x^2)/2$ using that endpoint, by integrating the derivative toward the midpoint. Summing the retained and missing terms, the total of the bracketed factors is at least 16.46, with at most two contributed by the missing points. Thus on $0<l\le t\le T$,
$$
 Q_1+Q_2 \ \ge\ N(l,T)=16.46-14.46(2T)^2/3-2T-.034/(2l). \tag{3}
$$
Here $(1-e^{-S})/S\ge1-S/2$ and $\tanh S\ge1-e^{-S}$ are used. In particular on $[.067,.12]$, both $Q_i$ are positive since $N>1/.067$ and $Q_i\le 1/t$.

## Two anchor equations

Write $e=e^T$, $c=\cosh T$, and define $B=(K+V(e-1))\,c\,\sinh(T)/(2T)$ with continuous interpretation at zero. For any label, move from a trial endpoint back to its midpoint. The force pullback identity (3) in [the one-charge calculation](../center/OMIT.md) gives
$$
 \|H_i(Z_\pm)\|\le \widetilde D_i^2\|H_i(X_\pm)\|
       +\widetilde D_i\frac{\sinh t}{2}\,(K+V(e-1)),\quad
 \widetilde D_i=1/D_{z_i}^\pm .
$$
Indeed, the matrix in that identity acts at the endpoint. Its summand after removing the weight $1/r$ is $bI+2ww^T/(1+b)$ with unit $w$, $b\in[1/e,e]$. Its difference from the summand at $b=1$ has norm at most $e-1$, since the differences of its two eigenvalues are $b-1$ and $(b-1)b/(1+b)$. At an anchor $\widetilde D_i^++\widetilde D_i^-\le2\cosh t$. Thus the norm of the difference of the two midpoint forces at that anchor is at most $BS$.

For a fixed receiver $a$ let $f_a(p)=\pi_a p/|p-a|^3$. With $r=|p-a|$, $s=|q-a|$ we use
$$
 \frac{|p-q|}{(rs)^{3/2}}\le\|f_a(p)-f_a(q)\|
 \le h(\sqrt{rs})\,|p-q|. \tag{4}
$$
The lower inequality needs $\max(r,s)<\sqrt2$ and is used only at the designated short edge. The proof of (5) in the one-charge calculation works up to this limit because $2(1-\max(r,s)^2/4)\ge1$. Here $r,s\le.92e^{.12}<\sqrt2$.

For the upper inequality put $r=2\sin u$, $s=2\sin w$, $u,w\in(0,\pi/2]$. The force magnitudes are $\cos u/r^2$ and $\cos w/s^2$. The ratio of their absolute difference to the polar chord $2|\sin(u-w)|$ is
$$
 \frac{2(1+\cos u\cos w)}{r^2s^2}
 \frac{\sin((u+w)/2)}{\cos((u-w)/2)}
 \le\frac{4-rs/2}{r^2s^2}.
$$
The two factors use $\cos u\cos w\le1-\sin u\sin w$ and $u,w\le\pi/2$. For the azimuthal term the length ratio is $(rs)^{-3/2}\le h(\sqrt{rs})$. Combine the squared terms, taking limits at equal radii or an antipode.

Apply (4) to the short and cross pairs at each of the two retained anchors. All other retained terms cancel. Let $k_i$ be the product of the two midpoint short lengths raised to the $3/2$ power, and $b_i$ the value of $h$ at the geometric mean of the two midpoint cross lengths. We get
$$
 d_i\le k_i(BS+b_i d_j),\qquad j\ne i . \tag{5}
$$
Use $A,H$ below for the arithmetic means of the corresponding **endpoint statistics**. The linear relation $A+.315(H-1/8)\le.45$ is preserved. Put $k=(k_1+k_2)/2$, $b=(b_1+b_2)/2$. Then
$$
 k\le\theta A,\qquad b\le\eta H,\qquad
 \eta=2e^2-e,\quad
 \theta=
 \begin{cases}
 c^3 & Q_1,Q_2\ge0,\\
 (ce)^{3/2} & \text{otherwise}.
 \end{cases}
$$
For the first bound, the product of boost denominators at a shared anchor is at most $c^2$ and at least 1. At the two missing versions the product is at most $e^2$, and at most $c^2$ if $v\cdot u_i\le0$, by AM–GM. The transformed chord relation and AM–GM on cubes give the claim. For a cross pair the geometric mean of the midpoint lengths is at least $e^{-1/2}$ times the geometric mean at the endpoints. Now $h(e^{-1/2}z)\le(2e^2-e)h(z)$ for $0<z\le2$, and $h(\exp x)$ is convex for $x\le\log 2$. This proves the second bound.

The [scalar comparisons](inverse.py) bound $(ce)^{3/2}$ by $ce(1+ce)/2$ and use the [upper series bounds](../center/omit.py) for hyperbolic functions and exponentials. They verify $\theta\eta(.45)^2<.315$. Therefore
$$
 \frac1k-b\ge \frac1{\theta A}-\eta H
 \ge \frac1{.45\theta}-\eta/8>0.
$$
The middle comparison uses the tangent line of $1/A$ at .45. In particular $k_1k_2 b_1 b_2\le k^2 b^2<1$. Solving the two inequalities (5) and using $k_1k_2\le k^2$ gives
$$
 d_1+d_2\le \frac{2BS}{1/k-b}\le S\,D(T),\qquad
 D(T)=\frac{2B}{1/(.45\theta)-\eta/8}. \tag{6}
$$
At $t=0$ the same comparison gives $d_1=d_2=0$ directly.

For each of the five intervals with endpoints $.005,.006,.010,.025,.067,.120$, [inverse.py](inverse.py) verifies $D(T)<N(l,T)$, using the positive-drop improvement only on the last interval. This contradicts (3) since $S(Q_1+Q_2)\le d_1+d_2$. The remaining case satisfies
$$
 0<t<.005,\quad d_1+d_2\le12.8 S,\qquad S=2t . \tag{7}
$$

## Comparing boost gradients

For this section use $T=.005$, $e=\exp T$ and $d_*=25.6T=.128$. On either half boost line, the energy $F$ satisfies
$$
 F''>204.9 \tag{8}
$$
by the [universal conformal curvature comparison](../globalplus/CURVATURE.md). This estimate applies at every intermediate tuple because distinct points stay distinct under a boost.

We next show
$$
 \|g(Z_+)-g(Z_-)\|<183.9 S . \tag{9}
$$
Let $\delta_i$ be the displacement between the two versions of any midpoint label, zero on retained rows. Their norms sum to at most $12.8 S$. For $Z$ either midpoint tuple and $g$ viewed as a function of unconstrained Euclidean positions, differentiation gives
$$
 D_i g(Z)[u]=\tfrac12 (V_i I+N_i)\pi_i u+
       \tfrac12 N_i z_i(z_i\cdot u)+z_i(H_i\cdot u).
$$
Indeed, the ambient gradient of the single-site potential is $H_i-V_i z_i/2$. Also $|z_i\cdot\delta_i|=|\delta_i|^2/2$ and $\|N_i z_i\|\le12$ since each of its 24 terms has magnitude $1/2$.

To compare the tangent compression with that at the endpoint, write
$$
 K_1=K+V(2(e-1)+(e+1)T),\qquad h_1=.1e^2+e\,\sinh(T)(K+V(e-1))/2 .
$$
Then $\|(V_i I+N_i)\pi_i\|\le K_1$ and $\|H_i\|\le h_1$ at the two moving midpoint rows. The latter follows from the pullback. For the former, along a boost a unit chord direction $w=(x_j-x_i)/r_{ij}$ satisfies $\dot w=-(v\cdot w)(x_i+x_j)/2$ up to the sign of the boost. Its speed is at most 1. The weight $1/r$ changes by at most $(e-1)/r_{\rm end}$. Comparing the two matrices in fixed axes therefore costs at most $V(2(e-1)+eT)$ in operator norm. Rotate the endpoint tangent plane to the midpoint tangent plane by a rotation of angle at most $T$. Conjugating the endpoint matrix by this rotation preserves the identity term and changes each unit dyad by at most $T$ in operator norm. This costs at most $VT$ more. We conclude that
$$
 \|Dg(Z)[\delta]\|\le12.8 S (K_1/2+h_1+3d_*).
$$

It remains to pay for using the average of these endpoint differentials. On one pair put $w=\delta_i-\delta_j$, $w'=\delta_i+\delta_j$, and let $r,s$ be its two lengths. For $f=1/r$ write $\dot f_\pm$ for its directional derivatives along the common displacement. The [reciprocal-chord endpoint identity](../alternatives/README.md) gives
$$
 \left|\Delta f-\tfrac12(\dot f_++\dot f_-)\right|
 \le\frac{\|w\|^3}{2r^2s^2}
$$
because $\|w\|\le d_*<.58/e\le\min(r,s)$ ensures the length ratio lies between $1/2$ and 2. Further,
$$
 |\dot f_+-\dot f_-|\le \|w\|^2(r^{-3}+s^{-3}).
$$
Indeed, using $r$ at the plus endpoint, the signed difference is
$$
 \tfrac12(r^2-s^2)(s^{-3}-r^{-3})-\tfrac12\|w\|^2(r^{-3}+s^{-3}).
$$
Use $|r-s|\le\|w\|$ and $(r+s)/(r^2s^2)\le r^{-3}+s^{-3}$. For the pair contribution $(z_i+z_j)f/2$ to $g$, the average of the two differential products introduces the additional covariance term $w'(\dot f_+-\dot f_-)/8$. The average of the two vector factors $(z_i+z_j)/2$ has norm at most one. These identities bound the pair remainder by
$$
 \frac{\|w\|^3}{2r^2s^2}+
 \frac{\|w'\|\,\|w\|^2}{8}(r^{-3}+s^{-3}).
$$

For a pair of one retained and one missing point use $\|w\|=\|w'\|=d_i$ and $2/(r^2s^2)\le r^{-4}+s^{-4}$. The row-sum bounds grow by at most $e^4$ and $e^3$ respectively. For the single mutual pair, both norms are at most $12.8 S$ and both chords are at least $r_*=1.15/e$. Thus the total remainder divided by $S$ is at most
$$
 12.8d_*^2\left(31.2e^4/2+23e^3/4+1/(2r_*^4)+1/(4r_*^3)\right).
$$
Adding the differential estimate gives (9), by [the exact scalar check](inverse.py). The printed decimals in that check are only diagnostics.

Integrate (8) from each midpoint to its endpoint and subtract the two directional derivatives. By (9),
$$
 (204.9-183.9)S\le\|g(X_+)\|+\|g(X_-)\|.
$$
The displacement assertion follows by adding the two half-boost lengths and the corresponding $d_i$.

## Coordinates and effectiveness

Keep the same ordered 23 labels and designated anchors in a comparison. Send three distinct retained points to $0,1,\infty$ in the complex sphere, as in [the one-charge construction](../center/OMIT.md). The other 20 complex positions specify the conformal class. Changing a matching is a discrete choice. We may choose the normalization triple independently of the two force anchors. The complex moduli can all be taken below **3.43**, the spatial norm of the correcting boost below **.63**, and every normalized chord above **.322**.

Here is the change to the [one-omission domain proof](../center/DOMAIN.md). For either missing point $p$ there are at most eight labels with $p\cdot x<-.795$. Otherwise the sum of $(p\cdot x-.4)^2$ over all 25 points would exceed $9(1.195)^2$, while inertia and centroid give at most $8.54+.8(.017)+25(.4)^2$. Choose a retained point outside both sets. Its antipode has a dot product greater than .795 with some point, by [support](../fan/README.md). That point is retained too. These two labels can serve as the poles.

Use $K=.47$ instead of .43 in the third-label test of that proof. Subtract $2K^2(1+2\cdot.321)$ to pay for the two omitted labels. The lower bound stays strictly positive. In that proof's notation the time component satisfies $h<1.18$, giving the stated boost and separation bounds. Before choosing the order of the poles one gets $|z_i|<5.71$. Interchanging them if needed to ensure $r_{bc}\le r_{ab}$ gives $|z_i|\le2/.5838<3.43$. These comparisons run in [domain.py](../center/domain.py) with the two-omission flag.

For fixed retained points the two anchor equations can be solved locally by substituting the [explicit single-charge inverse](../center/OMIT.md) alternately at the two anchors. The product of the two local Lipschitz constants is strictly below one by (4)–(5) at $t=0$. All inequalities are strict at an actual minimizer with the chosen ordered labels. Therefore sufficiently small closed balls around the two missing positions give a contracting substitution in a weighted maximum norm. Nearby retained representatives still admit such balls, by continuity and the same strict product bound. A dense search over trial boosts and approximate missing points can consequently find admissible enclosures with arbitrarily small boost gradient near a true solution. The displayed inverse estimate controls the distance to any true completion with those labels. Failure of an individual trial is inconclusive.

The inverse estimate establishes uniqueness **given** the 40 coordinates and the ordering, without covering the continuous domain of those coordinates. A full classification still requires that further step.
