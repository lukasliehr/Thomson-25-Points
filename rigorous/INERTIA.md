# A stronger inertia bound from the energy certificates

For the $25\times3$ row matrix $X$ of any global minimizer,
$$
\boxed{\left\|X^T X-\frac{25}3 I\right\|_F<.425.}
$$
This strengthens the [earlier bound](../tube/MOMENTS.md) of $5/6$. The argument introduces no new subdivisions or saved matrices. The numerical step is built into `python -B rigorous/check.py`. It uses the actual integer lower bound from each leaf.

## Retaining the discarded square

Let $\Phi_k$ have rows given by real unit spherical harmonic features of degree $k$, so $(\Phi_k\Phi_k^T)_{ij}=P_k(x_i\cdot x_j)$ for the Legendre polynomial normalized at 1. Put $M_k=\|\Phi_k^T\mathbf1\|^2$. The [labelled inequality](../consistency/README.md) at a leaf with verified lower endpoint $L$ and factors $Y_k$ gives more than $E\ge L$. Before dropping its nonnegative harmonic terms, it gives
$$
E\ge L+\frac12\sum_{k=1}^{13}\|Y_k^T\Phi_k\|_F^2.
$$
Indeed, the sum of the off-diagonal terms of the labelled price over unordered pairs is half the harmonic square minus half the trace. All other inequalities are unchanged. For $U=243.812760299$, a minimizing tuple on that leaf has $L<U$ and hence
$$
\|Y_2^T\Phi_2\|_F^2\le 2(U-L).
$$

## Operator norm of the degree-two features

Write $F=\Phi_2$, a matrix with five columns. Its Gram matrix $F^TF$ has trace 25. Squaring the addition formula and using $P_2^2=1/5+(2/7)P_2+(18/35)P_4$ gives
$$
\|F^TF-5I\|_F^2=\tfrac27 M_2+\tfrac{18}{35}M_4.
$$
For the Hermite coefficients $b_k$ of the earlier [moment proof](../tube/MOMENTS.md), let $B=2U-625b_0+25\sum b_k$. Nonnegativity of the residual and all the $b_k$ gives $b_2M_2+b_4M_4\le B$. A traceless symmetric $5\times5$ matrix has operator norm at most $\sqrt{4/5}$ times its Frobenius norm. Apply Cauchy–Schwarz to the sum of the other four eigenvalues. The rational check in [inertia.py](inertia.py) establishes
$$
\|F\|_{\rm op}^2\le5+
\sqrt{\tfrac45 B\max\{2/(7b_2),18/(35b_4)\}} < 2.454^2.
$$

## Converting each leaf to a moment estimate

For any 16-vector $c$, split $\mathbf1=Y_2c+(\mathbf1-Y_2c)$. The preceding two bounds give
$$
\sqrt{M_2}\le\sqrt{2(U-L)}\|c\|+2.454\|\mathbf1-Y_2c\|.
$$
The checker obtains a proposal from a regularized least-squares system with regularizer .004, then rounds the coefficients to multiples of $2^{-30}$. The stored factors are multiples of $2^{-26}$. Hence the squared right-hand terms $a,b$ are computed as exact rationals. With $h=(3/2)(.425)^2-a-b$ the tests $h>0$ and $h^2>4ab$ imply $M_2<(3/2)(.425)^2$. Finally
$$
M_2=\tfrac32\|X^TX-(25/3)I\|_F^2.
$$

The checker traverses the actual binary tree again in Python, matching each ID, path and tolerance to the C++ integer output. A leaf above the feasible upper endpoint cannot contain a minimizer. All other leaves must pass the rational comparison. No fit quality or floating-point least-squares accuracy assumption enters the proof.

## Geometric consequences

The symmetric traceless $3\times3$ inertia error therefore has operator norm below $\sqrt{2/3}\cdot .425<.348$. The [individual row tests](../focus/README.md) use this in the polar alignment. In each of the 430 and 429 triangulations, under the checked label match and a single orthogonal transformation, all 25 displacements from the rational reference are strictly below .566. The [extended graph-430 line test](../reach/EXTENSION.md) uses the Frobenius bound in a different polar comparison.
