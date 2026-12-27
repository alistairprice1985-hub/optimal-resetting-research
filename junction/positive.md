# Constant-speed Y trees and strictly positive optima

AI utilising a research process developed by Alistair David Bates Price. Internal proof note. I can exclude two strictly positive global minimizers for a range of length ratios, including all equal-length cases and the family in `constant.tex`. The full question for unequal lengths is open in this note.

## Result

Suppose the density is identically one and the lengths of the reflecting segments are $x,y>0$. If $|x-y|/(x+y)\le 1/4$ (equivalently the longer is at most $5/3$ times the shorter), there cannot be two distinct strictly positive global optima. More generally a horizontal level has at most three positive contacts counting multiplicities. This statement still permits one endpoint minimum and one interior minimum. A different exclusion follows from `short.tex` for arbitrary length ratio if $\min(x,y)^2\le (b^2+c^2)/2$, since $-\rho'(0)/\rho(0)=\ell^2/3$.

## The coefficient argument

Let $a=x+y$, $d=x-y$, $p=2b-1$, $z=\sqrt r$ and $c_q=\cosh(qz)$. By the transfer formula at constant speed,
$$
 4 c_x c_y z^2(M(r)-m)
 =3 c_{a+1}+c_{d+1}+c_{d+p}-c_{a+p}-2(1+m z^2)(c_a+c_d).
$$
Indeed the first factor in $1/F$ is $\cosh z+\sinh z\tanh(xz)$ and the term with $\tanh(yz)$ equals $\sinh((1-b)z)\cosh((b+x)z)\tanh(yz)/c_x$. The displayed entire series has zero constant term. For even $k\ge2$ the sign of its coefficient at $z^k$ is that of $T_k-m$, with
$$
 T_k=\frac{3(a+1)^k+(d+1)^k+(d+p)^k-(a+p)^k-2(a^k+d^k)}
 {2k(k-1)(a^{k-2}+d^{k-2})}.
$$
We show that for even $k\ge4$,
$$
 T_{k+4}-(1+\lambda)T_{k+2}+\lambda T_k>0,\qquad
 \lambda=1-3/(2k).
 \tag{1}
$$
Thus once an increment is nonnegative, all succeeding increments are positive. From $k=4$ onwards the sequence first decreases then increases (either portion may be empty). There are at most two changes of sign in $T_k-m$ on this tail and at most three including $k=2$.

For completeness the rule of signs here applies to entire series. After removing any leading zero coefficients and dividing out the corresponding power, a series with no sign changes has no positive roots. Otherwise divide by the power belonging to the last term of the initial same-sign block and differentiate. The preceding terms reverse signs, the chosen term vanishes, and the subsequent terms keep their signs. This removes a sign change, with any negative powers cleared by a positive monomial. Rolle's theorem including multiplicities finishes the induction. Two positive global optima would already require four roots counted with multiplicity.

### Proof of (1)

Write $u=d/a$, $t=|u|\le1/4$, $v=1/a$. For even $k\ge4$ the binomial expansion is
$$
 2T_k=\sum_{j=1}^k v^{j-2} B_{k,j} F_{k,j},\qquad
 B_{k,j}=\frac{\binom{k}{j}}{k(k-1)},\qquad
 F_{k,j}=\frac{3-p^j+(1+p^j)u^{k-j}}{1+t^{k-2}}.
$$
Denote the weighted second difference on the left of (1) by $\mathcal D$. Put $U_j=3-p^j\ge2$. Since $0\le1+p^j\le U_j$, for $j\ge3$
$$
 |F_{k,j}/U_j-1|\le t^{k-j}+t^{k-2}\le (5/4)4^{-(k-j)} .
 \tag{2}
$$
We also have $0\le1-F_{k,1}/U_1\le(5/4)4^{-(k-2)}$ and $B_{k,2}F_{k,2}=1+(1-p^2)/(1+t^{k-2})$.

For $j=1,2,3$ respectively these estimates give
$$
 \mathcal D(B_{k,1}F_{k,1})\ge U_1 A_k,\qquad
 \mathcal D(B_{k,2}F_{k,2})\ge -B_k,\qquad
 \mathcal D(B_{k,3}F_{k,3})\ge U_3 C_k,
$$
where
$$
 A_k=\frac{5-9/k}{(k-1)(k+1)(k+3)}
 -\frac54\left(\frac{\lambda 4^{2-k}}{k-1}+\frac{4^{-k-2}}{k+3}\right),
 \quad B_k=\lambda 4^{2-k}+4^{-k-2},
$$
$$
 C_k=\frac16\left[\frac3k-
 \frac54\big(\lambda(k-2)4^{3-k}+(1+\lambda)k4^{1-k}+(k+2)4^{-1-k}\big)\right].
$$
For example $B_{k,1}=1/(k-1)$ and $B_{k,3}=(k-2)/6$. For $j=1,2$ the middle factor's error helps and was discarded. For every even $k\ge4$,
$$
 k^3 A_k>3/5,\qquad k^2B_k<2/3,\qquad k C_k>7/50 .
$$
These follow by direct substitution at four. For $k\ge6$ the first positive term in $k^3 A_k$ is at least $(5-9/6)/(1+3/6)=7/3$. Bound $\lambda$ by one in the errors and bound the errors after scaling at $k=6$ since polynomial factors of degree at most three times $4^{-k}$ here decrease thereafter (for $k-2$ use the ratio $(k-1)/(k-2)\le5/4$). In particular $16A_k C_k>B_k^2$. The sum of the three contributions is strictly positive by $2A_k/v+2C_k v\ge4\sqrt{A_k C_k}$.

For $4\le j\le k$, set $h=k-j\ge0$. Abbreviate $B_{k,j},B_{k+2,j},B_{k+4,j}$ by $B_0,B_1,B_2$. Since $B_{k,j}=\binom{k-2}{j-2}/(j(j-1))$, the ordinary second difference at step two is at least $4\binom{k-2}{j-4}/(j(j-1))$ by Pascal's rule twice. The weighted second difference is larger or equal, since $B_1\ge B_0$ and $\lambda<1$. Dividing by $B_1$ gives
$$
 \mathcal D B_{k,j}/B_1\ge 4(j-2)(j-3)/(k(k-1))\ge 8/((h+4)(h+3)).
$$
Let $e_i=(5/4)4^{-h-2i}$ for $i=0,1,2$, replacing $e_0$ by $1/16$ if $h=0$ since then $F_{k,k}/U_k\ge1/(1+t^{k-2})$. By (2), bounding the last and first terms from below and the middle one from above gives
$$
 \frac{\mathcal D (B_{k,j} F_{k,j})}{U_j B_1}
 \ge (1-e_2)\frac{8}{(h+4)(h+3)}-2(e_1+e_2)-e_0>0 .
$$
Indeed subtract the baseline $(1-e_2)\mathcal D B_{k,j}$ first and use $B_0\le B_1$. The final strict inequality holds directly at $h=0,1$, then persists because the errors decrease fourfold per step whereas the positive main term decreases by less than a factor two. For $j=k+1,k+2$ only the last two rows contribute, and $B_2/B_1\ge (k+2)(k+1)/6\ge5$. Here $F_{k+4,j}\ge U_j(1-5/64)$, $F_{k+2,j}\le2U_j$, which suffices. The two remaining contributions $j=k+3,k+4$ are strictly positive from the last row alone. This proves (1).

## Limitation

The weighted inequality (1) is not valid for every length ratio. For example, at $k=4$, $u=-9/10$, $p=99/100$, the coefficient of $1/v$ in $2\mathcal D T_k$ is exactly $-14973470857/19617166940000$, so (1) fails for all sufficiently small positive $v$. This is a counterexample to that attempted proof, not to uniqueness. Outside this proved range I have no validated example of two strictly positive global optima or proof of impossibility.
