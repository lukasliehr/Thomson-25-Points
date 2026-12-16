# An alternative projector estimate for the Hessian

This shorter estimate gives at least 26 positive directions. The [coupled comparison](../globalplus/AGGREGATE.md) and [boost correction](../globalplus/SPREAD.md) prove stronger bounds and suffice for the main result. Run [check.py](check.py) after the [pointwise estimates](../globalplus/RADIAL.md). It uses the elementary polynomial routines of the [one-pole proof](../single/README.md).

Use the notation of the [trace calculation](../globalplus/AGGREGATE.md#1-the-trace-objective), with $z=21$, $L=10.68$, $R=13.971$ and $D=11.422$. We have $0\le a_i\le D$ by the bounds on the two eigenvalues. Choosing each meridian axis along a maximizing eigenvector gives $a_i=\sum_{j\ne i}d(r_{ij})\cos(2\phi_{ij})$ with $d=3c/(2r^3)$. Therefore
$$
 \operatorname{tr}(H^2)-42\operatorname{tr}(H)
 \le -50LR+\sum_{i\ne j}\big(W_{21}(r_{ij})+2D d(r_{ij})\cos(2\phi_{ij})\big).
$$
Indeed $2\sum_i a_i^2\le2D\sum_i a_i$.

For degree $k\ge2$ let $E_i$ project onto the two-dimensional harmonic order-two frame at $x_i$, and $e_i$ be its unit cosine vector. By the [meridian formulas](../globalplus/AGGREGATE.md#3-comparing-two-local-order-two-frames), $\operatorname{tr}(E_i E_j)=C_k(t)^2+(D_k^*(t))^2$. For degrees two through seven the block records in [coefficients.json](coefficients.json) prove
$$
 C_k(t)^2+(D_k^*(t))^2\le\mu/r-g(t)
$$
by clearing $r$ and using exact Bernstein coefficients. All nonconstant Legendre coefficients of $g$ are nonnegative. Put $B=2\mu U-625g_0+25g(1)$ and $n=2k+1$. The sum $E$ of the projections has trace 50 and $\operatorname{tr}(E^2)\le B+50$ by the addition formula. The trace-free part has squared norm at most $B+50-2500/n$. Cauchy–Schwarz on the other $n-1$ eigenvalues bounds the largest eigenvalue by
$$
 50/n+\sqrt{(n-1)(B+50-2500/n)/n}.
$$
Hence $|\sum e_i|^2\le25\|E\|_{\rm op}\le625\rho_k$, with $\rho_k=.434,.344,.394,.556,.543,.499$ in order. The first inequality follows by taking a scalar product with any common unit vector and using $e_i=E_i e_i$. For higher degrees take $\rho_k=1$ by the triangle inequality.

For the main record, at both endpoints $\sigma=\pm1$ the program multiplies by $r^6$ and verifies
$$
 W_{21}(r)+2D d(r)\sigma\le\mu/r-g(t)+\sigma(1-t^2)\sum_{k\ge2}q_k P_k''(t).
$$
This suffices for $\sigma=\cos(2\phi_{ij})$. With $S_k=\sum_i\Phi_k(x_i)$, the ordered sum of the angular term of degree $k$ equals $q_k\langle\sum_i e_i,S_k\rangle/\sqrt{w_k}$, where $w_k=2(k-2)!/(k+2)!$. The diagonal vanishes. Combining it with $-g_k|S_k|^2$ costs at most $625\rho_k q_k^2/(4w_k g_k)$ by completing the square. A zero denominator must have zero numerator. All coefficient records use scale $10^{11}$. With the energy bound $U=243.812760299$, subtracting the base $B$ and the costs from $50LR$ gives
$$
 42\operatorname{tr}H-\operatorname{tr}(H^2)>11080.
$$
This exceeds $25(21)^2+22(.05)(42-.05)$, proving at least 26 eigenvalues above .05 after accounting for the three rotational zeroes. This method has no role in the stronger 31-direction estimate.
