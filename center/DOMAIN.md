# Bounding the 42-coordinate domain

The [one-point reduction](OMIT.md) leaves 21 complex coordinates. We can choose the three normalization labels so that **every complex modulus is below 5.43**, every retained chord in the normalized configuration is above .336, and the correcting boost has spatial parameter of norm below .58. With two discrete anchor choices the complex radius is below 3.43. These bounds use [the support theorem](../fan/README.md), [separation](../marked/README.md) and [the degree-seven moment budget](../tube/MOMENTS.md). Run `python -B center/domain.py` for the rational checks.

Keep the anchor $a$ incident to the deleted chord. Choose a pole $c$ with $a\cdot c<-.795$ by the support theorem at $-a$. The pole is distinct from the missing point. Let
$$
 u=(a-c)/\|a-c\|,\quad m=(a+c)/2,\quad h_0=\|a-c\|/2,\quad\eta=\|m\|.
$$
Then $h_0^2>.8975$ and $\eta<.321$. Use the unit vector $w=m/\eta$ if $\eta>0$, any perpendicular to $u$ otherwise.

We show that there is a third retained label $b$ with $|u\cdot b|<.43(1-m\cdot b)$. Put $s=u\cdot x$, $z=w\cdot x$, $K=.43$ and $W(s)=(1-5s^2/4)^2$. Sum the test
$$
 (K^2-s^2-2K^2\eta z)W(s)
$$
over the original 25 points. This test is bounded above by $(K^2(1-\eta z)^2-s^2)W(s)$ and it is nonpositive at $a,c$. At the missing point it is at most $K^2(1+2\cdot.321)$ since $W\le1$.

Expand $(K^2-s^2)W(s)=\sum_{k=0,2,4,6}A_kP_k(s)$ and $W(s)=\sum_{k=1,3,5}D_kP'_k(s)$. Besides $|\sum_iP_k(u\cdot x_i)|\le\sqrt{M_k}$ use
$$
 \left|\sum_i (w\cdot x_i)P'_k(u\cdot x_i)\right|
 \le\sqrt{k(k+1)M_k/2}.
$$
Indeed, differentiate the unit harmonic feature at $u$ along $w$. Its derivative has squared norm $P_k'(1)=k(k+1)/2$ by differentiating the addition formula on a great circle in both variables. The even and odd degrees are disjoint. Cauchy–Schwarz and the common energy budget give the following lower bound on the test sum,
$$
 25A_0-\sqrt{.479\left(\sum_{k=2,4,6} A_k^2/b_k
 +(2K^2\cdot.321)^2\sum_{k=1,3,5} k(k+1)D_k^2/(2b_k)\right)} .
$$
The exact test shows this exceeds $K^2(1+2\cdot.321)$. Therefore a retained label different from $a,c$ passes the strict test as claimed.

Map $a,b,c$ to $0,1,\infty$. The normalized chords $ab,ac,bc$ are $\sqrt2,2,\sqrt2$. Write $(h,B)$ for the first row of the inverse Lorentz transformation and $D_i=h+B\cdot y_i$ on the normalized sphere. Since $y_a,y_c$ are antipodal, $2h=D_a+D_c$. The chord formula gives
$$
 h=\frac{r_{ab}/r_{bc}+r_{bc}/r_{ab}}{r_{ac}}
   =\frac{1}{h_0\sqrt{1-Q^2}},\qquad
 |Q|=\frac{|r_{ab}^2-r_{bc}^2|}{r_{ab}^2+r_{bc}^2}<h_0 K .
$$
Since $x(1-K^2x)$ increases for $0\le x\le1$, we have $h<1.156$ and $\|B\|=\sqrt{h^2-1}<.58$. Consequently all normalized chords exceed $.5838/(1.156+.58)>.336$. The [cross ratio](OMIT.md) gives
$$
 |z_i|\le \frac{2}{.5838}\sqrt{\frac{1+K}{1-K}}<5.43 .
$$
Alternatively interchange the roles of the two poles when needed to arrange $r_{bc}\le r_{ab}$. This makes the anchor either $0$ or $\infty$ and gives $|z_i|<2/.5838<3.43$.
