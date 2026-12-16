# Pointwise bounds at a marked charge

Run `python -B single/check.py` and `python -B single/cross.py` after [separation](../marked/README.md), the [moment estimate](../tube/MOMENTS.md) and [centroid comparison](../metricplus/CENTROID.md). We assume a stationary tuple of 25 distinct unit vectors with energy at most $U=243.812760299$. Put $t_{ij}=x_i\cdot x_j$, $r_{ij}=|x_i-x_j|$, $\pi_i=I-x_ix_i^T$ and
$$
 V_i=\sum_{j\ne i} r_{ij}^{-1},\qquad
 N_i=\sum_{j\ne i}\frac{(x_i-x_j)(x_i-x_j)^T}{r_{ij}^3}.
$$

For every marked label the following hold.

* $18.822<V_i<20.235$, $\sum r_{ij}^{-3}<23.96$, $\sum r_{ij}^{-4}<32.723$, $\sum r_{ij}^{-6}<78.618$.
* Both eigenvalues of the spherical Hessian for moving **only this point** are strictly between 1.795 and 25.637. Its trace is below 28.996.
* On the tangent plane the compression of $V_i I+N_i$ has eigenvalues in $(23.744,26.852)$. The difference of the two tangent eigenvalues of $N_i$ is below 2.066. Moreover $\|\pi_i N_i x_i\|<.164$ and $\|\pi_i(V_i I+N_i)\|_{\rm op}<26.853$.

All chord sums here omit the marked label. These numerical bounds only use the sublevel and geometry. Stationarity gives the stated separation, centroid and force identities. No graph matching enters this part.

## A comparison on the remaining 24 points

Take $x_i$ as north pole and a tangent unit vector as zero azimuth. For another point write $t=x_i\cdot x_j$, $r^2=2-2t$, $\phi$ for the azimuth, $h=1-r^2/4$, and $w=\cos^2\phi$. In particular the squared component of $x_j$ in the chosen tangent direction is $r^2 h w$. At an antipode the terms depending on $\phi$ vanish.

Each entry in [coefficients.json](coefficients.json) gives $\mu$, the coefficients $b_k$ of $b=\sum b_k P_k$, a number $c$ and two lists $p_k,q_k$, all divided by $10^{11}$. The comparison verifies $\mu>0$, $b_k\ge0$ for $k\ge1$ and
$$
 b(t)<\mu/r,\qquad
 \mu/r+L(t,\phi)-c>F(t,\phi),
$$
where
$$
 L(t,\phi)=\sum_{k\ge1}p_k P_k(t)+
 \sum_{k\ge2}q_k(1-t^2)P_k''(t)\cos(2\phi).
$$
Multiplying by $r$ and $r^6$ respectively gives polynomials on $[.5838,2]$. It suffices to check $w=0,1$ because dependence on $w$ is affine. The verifier transforms to the unit interval, clears denominators and proves positivity by dyadic Bernstein subdivision with integers.

By spherical harmonic addition, the two real components used at degree $k$ are $P_k(t)$ and $n_k(1-t^2)P_k''(t)\cos(2\phi)$, where $n_k^2=2/((k-1)k(k+1)(k+2))$. Complete squares in the sum of the features of the **other 24 points** at each degree. The internal energy of those points times $\mu$ is bounded below by
$$
 276 b_0-12\sum_{k\ge1}b_k+\sum_{j\ne i}L(t_{ij},\phi_j)-C,\qquad
 C=\tfrac12\sum_{k\ge1}\frac{p_k^2+q_k^2/n_k^2}{b_k}.
$$
The second coefficient vanishes at degree one. A zero denominator is allowed only with both coefficients zero. Adding the 24 pole interactions gives
$$
 \sum_{j\ne i}F(t_{ij},\phi_j)<\mu U-276b_0+12\sum_{k\ge1} b_k+C-24c .
$$

The rows `0`, `minus` and `rep`, `inv4`, `inv6` use $1/r,-1/r,r^{-3},r^{-4},r^{-6}$. The rows `1` and `tmin` use $\pm(1+h w)/r$. The `ray` row uses $(1-2w)h/r$. The spherical Hessian in the chosen tangent direction is the sum of $(3h w-t)/r^3$. The `high` and `low` rows test this expression and its negative, and `lap` uses its trace $(1+r^2/4)/r^3$.

## Removing the tangential and normal cross term

[The cross check](cross.py) uses a degree-seven polynomial $p=\sum y_kP_k$ and a scalar $\lambda$. It proves
$$
 (1-t^2)(1/r-\lambda/r^3-p'(t))^2<.0018^2.
$$
This is again a one-variable Bernstein test after multiplying by $r^6$. For a unit tangent direction $u$, the inverse-cube term sums to zero by stationarity. Bound the degree-one term by $.01645|y_1|$ and the remaining derivative terms together by
$$
 \sqrt{.479\sum_{k=2}^7 k(k+1)y_k^2/(2b_k^*)},
$$
where $b_k^*$ are the earlier moment polynomial coefficients. This follows by the differentiated addition formula as in the [normalization proof](../center/DOMAIN.md). Including $24\cdot.0018$ gives $|\sum u\cdot x_j/r_{ij}|<.328$. Since $\pi_i N_i x_i=-\tfrac12\sum\pi_i x_j/r_{ij}$, the off-diagonal block norm is below .164. Finally the required operator norm is below $\sqrt{26.852^2+.164^2}<26.853$ by adjoining the radial column to the positive tangent compression.
