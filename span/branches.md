# Moving the optimal rates together strictly decreases the spatial span

**Analytic supplement to [The least spatial span for multiple optimal Brownian resetting rates](paper.md)**

AI utilising a research process developed by Alistair David Bates Price

27 December 2026 · Unrefereed research note · The proof below has not been formalized in Lean.

## The question and its antecedents

For a Brownian searcher whose distance from the target is redrawn independently at time zero and at each Poisson reset, suppose two rates give the same smallest mean search time. If we bring the rates closer together while retaining their orders of contact, what happens to the ratio of the farthest to the nearest launch distance?

[Aoireumhal, finite layouts, lines 897–901](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/finite-layouts.zh-CN.md?plain=1#L897-L901) explicitly leaves global monotonicity of the span open for one slow double contact and one faster contact of order $2m-2$, with $m\ge3$. That manuscript already gives the two-site phase diagram and large-span expansion, a local calculation for three sites, a branch parametrization and a necessary endpoint balance. [The inverse theorem of fancy13513](https://github.com/fancy13513/distributed-resetting/blob/b62dc3c258be0ce8ee1016e0d08ea2fa18cfe31e/paper/en.typ#L28-L82) supplies existence and uniqueness at prescribed centers up to scaling, the subprobability zero bound and the starting quadrature construction. Sections 2, 3 and 6 of the [main paper](paper.md) supply the flat law estimates and the integral inequality used here.

We prove a strict derivative sign along the whole two-center curve, for every split of the multiplicity. The argument also allows fixed centers between the extremes. This gives a second route to the comparison among saturated layouts. The [priority discussion](priority.md) and the additional [queries](search/branch-queries.tsv) and [search records](search/branch-results.tsv) document overlap and search limits. An unindexed or inaccessible earlier proof remains possible.

## Statement

Take diffusivity one and choose length units so that the minimum mean time is one. Let $X$ take $m\ge2$ values $0<a=x_1<\cdots<x_m=B$ with positive probabilities $p_i$. Write

$$
F(z)=\sum_i p_i e^{-x_i z},\qquad T(z)=\frac{1-F(z)}{z^2 F(z)},\qquad D(z)=F(z)-\frac1{1+z^2}.
$$

Here $z$ is the **square root** of a resetting rate. Thus $D\le0$. Call the layout saturated if its distinct optimal centers $s_1<\cdots<s_k$ have even contact orders $2n_j$ with $\sum n_j=m$. Write $x_i^*$ for the ordered sites of the unique normalized single-contact layout of order $2m$ and $D_m=x_m^*/x_1^*$.

**Theorem.** Starting at any saturated layout with $k\ge2$, increase $a$ while holding the interior centers fixed, preserving the minimum time and all contact orders. There is a unique local continuation. Along it every site increases strictly, the slow center increases, the fast center decreases and the span $B/a$ has strictly negative derivative. At the first collision merge coincident blocks by adding orders and repeat. This terminates at the single-contact law. In particular $x_i<x_i^*$ for every $i$ initially.

**Corollary.** For fixed orders $2u,2v$ with $u+v=m$, the span is a real analytic function of $r=s_1/s_2$ on $(0,1)$ with strictly negative derivative. Its image is $(D_m,\infty)$. Each span in this interval determines exactly one such law up to length rescaling for this ordered pair of multiplicities.

## 1. Motion of the sites and centers

Set $d_j=2n_j-1$ at the two extremes and $d_j=2n_j$ otherwise. Use mass one and all $2m$ contact conditions. The unknowns for prescribed $a$ are the $m$ masses, the other $m-1$ sites and the two outer centers. Delete the highest derivative equation at each moving center. The remaining rows have zero center derivatives, whereas the deleted rows give two nonzero diagonal entries $D^{(2n_j)}(s_j)<0$ in these columns.

The other square block is nonsingular. A homogeneous variation at fixed $a$ would give

$$
Y(z)=\sum_i (\dot p_i-zp_i\dot x_i)e^{-x_i z}
$$

with a zero at zero and zeros of orders at least $d_j$ at the centers. These $2m-1$ zeros force zero in a space of dimension $2m-1$ because the $ze^{-az}$ term is missing. Here and below we use the exponential polynomial zero count, including multiplicities, from Section 2 of the main paper. Thus the analytic implicit function theorem applies.

Now dots denote actual derivatives with respect to $a$. The coefficient of $ze^{-az}$ is $-p_1$, so $Y$ is nonzero and the same $2m-1$ zeros exhaust its allowance. **Every $\dot x_i$ is positive.** Order the exponents $-x_i$ increasingly, each with columns $e^{-x_i z},ze^{-x_i z}$. The constraints on $Y$ have a null vector given by alternating maximal minors. Deleting the second column of any pair produces a positive confluent exponential determinant. The deleted indices all have the same parity, so all second coefficients have the same sign.

For the determinant sign here and below, order rows by increasing argument and then increasing derivative, and columns by increasing exponent then increasing power. Nonvanishing follows from the zero count. The sign for distinct arguments and exponents follows by coalescing the arguments to obtain the positive Vandermonde Wronskian. Taking ordered divided differences in either variable gives the confluent sign, with only positive factorial factors.

For large positive $z$, the term $-p_1 z e^{-az}$ determines a negative sign. Thus $Y$ is positive between the outer centers apart from its even zeros there, and negative below the first center on the positive axis. At either moving center,

$$
Y^{(2n_j-1)}(s_j)=-\dot s_j D^{(2n_j)}(s_j).
$$

Consequently $\dot s_1>0$ and $\dot s_k<0$.

## 2. Continuation to the flat layout

All centers stay in the initial compact positive interval. Also $F(s_k)\le e^{-a s_k}$ bounds $a$ from above. At a limiting parameter take a subsequence of masses and sites in the closed simplex and $[a_{\rm initial},\infty]$, respectively. Escaping atoms disappear with every transform derivative uniformly on compact positive intervals. When centers meet, repeated Rolle gives the sum of their multiplicities at the limit.

For clarity, if the remaining transform has $L$ distinct sites and total mass $P\le1$, put

$$
g_P(x)=(1-P)x+\sum_i p_i\min(x,x_i).
$$

Its Laplace transform is $(1-F)/z^2$. Subtract $F$ and apply $\prod_i(\partial_z+x_i)^2$. This kills the atomic terms and gives a strictly positive integral with density $g_P(x)\prod_i(x_i-x)^2$. Repeated weighted Rolle allows at most $2L$ zeros before applying the operator. The retained $2m$ conditions therefore imply $L=m$. No site or mass is lost, and no extra order of contact is possible.

The monotone sites and centers have limits. The limiting masses are unique by exponential interpolation. Without a collision the same implicit function theorem continues the branch. A collision thus occurs at its upper endpoint. Combine all simultaneous mergers and iterate at most $k-1$ times. The final law is the unique flat law by Sections 2–3 of the main paper. This proves the coordinatewise bounds **before** any assertion about the span's derivative.

## 3. One distribution bound for every saturated layout

Write $P(x)=\Pr(X\le x)$ and $M=\mathbb E X$. We need the inequality

$$
P(x)(M-a/2)\le 2(x-a/2)\qquad(x\ge a).
$$

For $x>B$ it is immediate. On $[a,B]$ put $z=\sqrt{P(x)}$, $K=1.36>e/2$, $y=Kx$, $c=Ka$, $b=KB$. Then $y\ge\max(c,z)$ since $e^{-2}P(x)\le F(2/x)\le x^2/4$. As $M\le z^2 x+(1-z^2)B$, it suffices to show

$$
bz^2(1-z^2)+(1-z^2/2)c\le(2-z^4)y. \tag{1}
$$

We need only estimates on the **flat** layout. In the center-one units of Section 3 of the main paper its extreme sites are bounded above by $\ell_m,b_m$, the extreme zeros of $L_m^{(1)}$. For the first use the single-block Rayleigh comparison of Section 2, for the last the signed-weight construction of Section 3. Passing to minimum-time-one units multiplies sites by $\nu_m<0.66/m$. By Section 2 above,

$$
c\le K\nu_m\ell_m,\qquad b\le K\nu_m b_m.
$$

For $m=2,3$ use $b_2<5$ and $b_3\le8$ to obtain $b\le2.4$. For $0\le z\le1/\sqrt2$,

$$
2.4z(1-z^2)\le 2.4\frac{2}{3\sqrt3}<1\le1+z^2/2-z^4.
$$

For $z\ge1/\sqrt2$ use $2z\le1+z^2$ and $0.4(1-z^2)\le z/2$ to obtain the same final bound on $2.4z(1-z^2)$. Multiplying by $z\le y$ and using $c\le y$ proves (1).

For $m\ge4$, interlacing gives $\ell_m\le\ell_4<0.75$ (evaluate $L_4^{(1)}$ at $0.75$), and $b_m\le4(m-1)$ by Section 3 of the main paper. Thus $c\le0.22$ and $b\le3.6$. If $z\le1/4$, then $3.6z(1-z^2)\le0.9$ and the preceding argument applies. For $1/4\le z\le1$ use $y\ge z$. The required lower bound on 100 times the right side minus the left side of (1) is

$$
-100z^5+360z^4-349z^2+200z-22.
$$

Substitute $z=(1+4t)/(4+4t)$ and multiply by $(4+4t)^5$. The ascending coefficients are

$$
7676,\quad73744,\quad85952,\quad20672,\quad116224,\quad91136 .
$$

All are positive, including the leading coefficient for the limiting endpoint. This establishes (1) without the finite frequency tests of Section 8 of the main paper.

## 4. How the fixed contacts affect the sign

Use the $2m-2$ dimensional space

$$
V=\operatorname{span}\{x^l e^{-s_jx}:0\le l<d_j,\ 1\le j\le k\}.
$$

Let $U\in V$ interpolate one at every site and have zero derivative at all interior sites. Put $h=1-U$. The zero count gives uniqueness, simple endpoint zeros of $h$, double interior zeros and no other zeros. Since $h(\infty)=1$, we get $h'(a)<0<h'(B)$. The $2m-3$ zeros of $h'$ at interior sites and between successive sites exhaust its allowance. Thus $h$ increases to one beyond $B$ and $U\ge0$ on $[a,\infty)$. For $h''$ the zeros between successive zeros of $h'$ and one beyond the last (since $h'$ there is positive and decays to zero) exhaust its allowance as well. As $h'$ rises through its first simple zero, $h''>0$ on $[0,a]$.

Set $g(x)=\mathbb E\min(x,X)$ and define the error functional

$$
E(f)=\int_0^\infty f(x)g(x)\,dx-\mathbb E f(X).
$$

It annihilates the full contact space of degrees $0$ through $2n_j-1$ at $s_j$ since

$$
E(e^{-z x})=-(1+z^2)D(z)/z^2.
$$

In particular $\int Ug=1$. At a fixed interior center the first missing moment $E_j=E(x^{2n_j}e^{-s_j x})$ is strictly positive by the exact even order and the sign of $D$.

**The coefficient $A_j$ of $x^{2n_j-1}e^{-s_j x}$ in $U$ at each fixed center is strictly negative.** Use Cramer's rule with the columns ordered by increasing $-s_j$. Replacing the last column of this block by the interpolation data for the constant inserts exponent zero. Moving that column to the end crosses an odd number of columns, since the slower blocks contain one reduced outer block and otherwise full even blocks. The ordered determinants in numerator and denominator are positive by Section 1.

Multiplication by $x$ leaves the moving blocks within their available orders. The fixed blocks contribute precisely

$$
E(xU)=\sum_{1<j<k} A_jE_j\le0,\qquad
E(xh')=\sum_{1<j<k}s_j A_j E_j\le0.
$$

Both errors have the needed direction. With $r_0(x)=\mathbb E[X\mathbf1_{\{X\le x\}}]$ we have $g-xg'=r_0$ almost everywhere. Integration by parts gives

$$
\int xUg\le M,\qquad
\mathbb E[Xh'(X)]\ge\int xh'g=2-\int U r_0,
$$

where undisplayed limits are zero and infinity. On $[0,a]$ we have $g(x)=x$. Convexity and $h(a)=0$ give $xh(x)\ge(a-x)h(a-x)$ for $0<x<a/2$ by comparing secant slopes to $a$. Pairing $x$ and $a-x$ yields

$$
\int_0^a (x-a/2)U(x)g(x)\,dx\ge a^3/12.
$$

Now $r_0\le P g$ since $g=r_0+x(1-P)$ and $r_0\le xP$. As $r_0=0$ below $a$ and $U\ge0$ above $a$, Section 3 gives

$$
\int U r_0\le \frac{2}{M-a/2}\int_a^\infty (x-a/2)Ug\,dx
\le 2-\frac{a^3}{6(M-a/2)}.
$$

In particular $\mathbb E[Xh'(X)]>0$. Keep the current test $h$ fixed while differentiating the law. The variation annihilates constants and $V$ by Section 1. Evaluating it on $h$ leaves only

$$
p_1 h'(a)+p_m\dot B h'(B)=0.
$$

Therefore

$$
0<\mathbb E[Xh'(X)]=p_m h'(B)(B-a\dot B),\qquad
\frac{d}{da}(B/a)<0.
$$

This proves the theorem.

## 5. Range of the two-contact family

By the inverse theorem cited above, prescribing centers $r,1$ and orders $2u,2v$ gives a unique probability layout with its own minimum time. Rescale to minimum time one. By Section 1 the ratio $r=s_1/s_2$ has strictly positive derivative in $a$, so the span is locally analytic in $r$ with strictly negative derivative. Section 2 gives the limit $D_m$ as $r$ increases to one.

At any center $s$ we have $1-F(s)>-sF'(s)$ by $e^t>1+t$ for $t>0$. Substituting the contact equations gives $s>1$. Thus $s_2>1/r$, and $a\le\log(1+s_2^2)/s_2$ tends to zero as $r$ decreases to zero. Meanwhile $e^{-B}\le F(1)\le1/2$. This proves the claimed range and uniqueness. In the fast-center-one convention the frequency parameter is $1/s_2$, strictly increasing along the same curve. Hence the sign holds in the parametrization of the earlier open question as well.

## 6. The two scales at large span

Let $p_0$ and $B_0$ be the center and farthest site of the minimum-time-one flat law with $u$ sites. For $u=1$ use the single-site optimizer, obtained by solving $t=2(1-e^{-t})$ for $1<t<2$ and rescaling its minimum time to one. Let $\ell_v$ be the smallest zero of $L_v^{(1)}$. Then the two-center span satisfies

$$
\frac{B}{a}=\frac{p_0 B_0}{\ell_v r}+O(r)\qquad(r\downarrow0).
$$

The two-site case already follows from [Aoireumhal, lines 479–533](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/finite-layouts.zh-CN.md?plain=1#L479-L533), which gives more terms there. The following argument combines that scale separation with the Gaussian starting rule in the inverse theorem.

Set $\varepsilon=1/s_2$. Seek $u$ far sites $X_i$ with masses $P_i$ and $v$ near sites $\varepsilon \xi_j$ with masses $\varepsilon^2 W_j$. Impose mass one and the $2u$ slow equations at an unknown $p=s_1$. At the fast end match the derivatives of orders zero through $2v-1$ at $z=1$ of

$$
\sum_i \varepsilon^{-2}P_i e^{-z X_i/\varepsilon}
+\sum_j W_j e^{-z\xi_j}
\quad\text{and}\quad
\frac1{z^2+\varepsilon^2}.
$$

Near positive $X_i$ and $z=1$, extend the first sum by zero for $\varepsilon\le0$. It is smooth and flat there at zero. At zero the two systems decouple. The far solution is the flat law with $u$ sites. The near solution consists of the ordinary Gaussian nodes for $y e^{-y}\,dy$ with quadrature weights $W_j e^{-\xi_j}$, since the matched derivatives of $z^{-2}$ give the signed factorials.

Both Jacobians are invertible. For the slow system remove the highest contact equation, leaving the mass row and $2u-1$ contact rows against $2u$ mass and site columns. The zero count gives invertibility and the last row detects $p$ by the nonzero order-$2u$ derivative. For the fast system use ordinary polynomial Hermite interpolation after the exponential change of weights. All explicit first derivatives in $\varepsilon$ vanish at zero. Thus the unknowns differ from their limiting values by $O(\varepsilon^2)$ by the smooth implicit function theorem. For small positive $\varepsilon$ all sites and masses are positive and distinct sites stay ordered. Saturation guarantees global optima. Finally $r=\varepsilon p$ has derivative $p_0>0$ at zero, so $a=\varepsilon(\ell_v+O(\varepsilon^2))$ and $B=B_0+O(\varepsilon^2)$ give the asserted expansion.

## Scope of the comparison

This argument moves the two outer centers simultaneously subject to the probability constraint. It makes no general claim about an arbitrary path of three or more centers. The compact-law reduction and approximation by smooth laws are separate results of the main paper. The strict derivative, the signed correction from fixed blocks and the general two-scale calculation are the parts to check against further work. The earlier authors' inverse problem, critical two-site analysis, local splitting calculation, contact classification and determinant test are prior results.

The additional English and Chinese web search on 27 December 2026 returned 458 ranked results from 35 queries (257 distinct URLs after removing redirect and error parameters). These are search results, including duplicates and irrelevant hits. Screening used titles, available excerpts and direct inspection of the closest manuscripts. It did not involve reading every result in full. The index missed some of the closest material, so we also rechecked the source repositories linked above. A separate alphaXiv search returned seven records, including our own preprints.

[Diffusion with two resetting points](https://arxiv.org/abs/2311.11897) and [Abrupt transitions in the optimization of diffusion with distributed resetting](https://arxiv.org/abs/2507.14483) provide the physical context for competing optima. [Refractory-cost monotonicity](https://zenodo.org/records/24805511) varies the wait at fixed spatial law. The span of a [visited trajectory](https://doi.org/10.1088/1742-5468/ad7852) measures a different quantity. [Exponential-polynomial interlacing](https://doi.org/10.1016/j.jmaa.2010.02.033) and quadrature comparison are methodological antecedents. We make no originality claim for the zero counts, determinant signs or Gaussian quadrature. The question here concerns the support ratio of the inverse law as two optimal rates approach one another.
