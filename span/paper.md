# The least spatial span for multiple optimal Brownian resetting rates

AI utilising a research process developed by Alistair David Bates Price

27 December 2026 · Unrefereed preprint

[LaTeX source](span.tex) · [Prior work](priority.md) · [Exact checks](verify.js) · [Check output](arithmetic.txt)

## Abstract

A Brownian searcher draws an independent random distance to the target at the start and after each Poisson reset. How large must the ratio of the farthest to the nearest distance be for $`m`$ different reset rates to minimize the mean search time? For every $`m\ge2`$ we show that the infimum is the span of the unique $`m`$-site law with a single contact of order $`2m`$ at unit rate. This candidate was known. Our proof rules out the remaining two-contact alternative by evaluating an endpoint variation as a weighted integral and controlling it by the distribution function of the launch distance. The same infimum holds for arbitrary compact launch laws separated from the target and for smooth densities on one interval. No such law attains it with $`m`$ distinct optima. After spatial rescaling every minimizing sequence has the same weak limit. The thresholds strictly increase with $`m`$, and we improve the remainder in the known two-term asymptotic to $`O(m)`$. The proof uses analytic inequalities and finite rational calculations.

## 1. Model and conclusions

Take Brownian motion of diffusivity one on the positive half-line with absorption at zero. At the start and at each ring of an independent Poisson clock the searcher draws a fresh distance $`X`$ of law $`\mu`$. Resets are instantaneous. Let $`0<a\le B<\infty`$ be the support endpoints. With $`q=\sqrt r`$ for reset rate $`r>0`$, put

```math
F(q)=\mathbb{E} e^{-qX},\qquad T(q)=\frac{1-F(q)}{q^2 F(q)} .
```

The hitting-time transform from $`x`$ is $`e^{-qx}`$ at argument $`r`$. Thus $`F(q)`$ is the probability of finishing an attempt before the clock rings, and $`(1-F(q))/r`$ is the mean duration of an attempt. Renewal gives $`T`$ as the mean time to absorption [1, 2, 4]. It diverges at both ends of the positive axis since $`T(q)\ge(e^{aq}-1)/q^2`$. Passing between $`r`$ and $`q`$ preserves multiplicities of positive contacts.

Call $`B/a`$ the span. Multiplying all distances by $`d>0`$ replaces $`T(q)`$ by $`d^2T(dq)`$. As in [7], write $`D_m`$ for the infimum of the span over laws on exactly $`m`$ sites with $`m`$ distinct global minimizers. A contact of order $`k`$ means a zero of order $`k`$ of the excess above the minimum.

**Theorem 1.** For each integer $`m\ge2`$ there is a unique probability law on $`m`$ positive sites with a contact of order $`2m`$ at $`q=1`$. Its span equals $`D_m`$.

The same infimum holds over all compact laws separated from zero with at least $`m`$ distinct optima and over the subclass with $`C^\infty`$ densities strictly positive in the interior of a single interval and zero outside it. No such law attains the infimum. After the nearest distance is rescaled to one, every minimizing sequence converges weakly to the correspondingly rescaled single-contact law.

Write $`\ell_n^{(\alpha)}, b_n^{(\alpha)}`$ for the smallest and largest zeros of $`L_n^{(\alpha)}`$ respectively. We abbreviate $`\ell_n=\ell_n^{(1)}`$ and $`b_n=b_n^{(1)}`$. Put $`\mathcal{L}_n=b_n^{(0)}/\ell_n`$.

**Theorem 2.** For every $`m\ge2`$,

```math
\mathcal{L}_m<D_m
          \ \le\ \frac{b_m}{\ell_{m+1}(1-33\ell_{m+1}/(50m\pi))}
          \ <\ \mathcal{L}_{m+1}.
```

In particular $`D_m`$ is strictly increasing. With $`j_{1,1}`$ the first positive zero of $`J_1`$ and $`\alpha_1`$ the largest negative zero of $`\operatorname{Ai}`$,

```math
D_m=\frac{16}{j_{1,1}^2}m^2+
         \frac{2^{10/3}\alpha_1}{j_{1,1}^2}m^{4/3}+O(m).
```

For three rates Theorem 1 identifies the already enclosed sixfold value [8, lines 645–653] with the actual infimum. In particular

```math
8.0618187645419395633864 < D_3 <
       8.0618187645419395633865 .
```

The decimal enclosure here is taken from that source. Sections 7 and 8 only need $`D_3<8.2`$ and prove it independently. The limiting law has *one* optimal rate. Layouts with $`m`$ distinct optimal rates can approach it arbitrarily closely.

### Earlier results and the missing comparison

The two-point transition and distributed resetting have been studied by Julián-Salgado, Dagdug and Boyer [2, 4]. Méndez, Flaquer-Galmés and Campos studied optimization for random reset positions [3]. He studied a fixed compact law with a varying refractory cost [5]. At zero wait an inverse theorem already gives a unique $`m`$-site layout for prescribed positive centers and even orders totaling $`2m`$ [6, Theorem 2].

Our direct starting points are the three manuscripts [7, 8, 9]. The first proves quadratic growth. The second proves the two-site threshold, bounds for arbitrary compact laws, a lower bound above $`4.25`$ for three sites, and a rigorous upper bound from the sixfold layout. It proves local increase for a competing split in the three-site problem, gives upper bounds for four through ten sites, and proves nonattainment among $`m`$-site layouts. Its final section already reduces a limiting optimizer to a single cluster or two clusters with multiplicities $`2`$ and $`2m-2`$ in increasing order of the centers. It supplies the necessary endpoint balance in the latter case, and the scalar characterization of the former. The asymptotic supplement [9] derives the two displayed coefficients, an $`O(m\log m)`$ remainder and limiting distributions for the sites and their probabilities. It also rules out a slower contact remaining on the macroscopic scale. The question of which cluster minimizes span for $`m\ge3`$ is explicitly left to a further comparison in [8, lines 1119–1126]. Theorem 7 of our related interval study [10] imposes no span bound.

Our main step in Sections 6–8 is to prove that the necessary balance cannot hold at a minimizing pair for *any* $`m`$. The proof needs only rough scale estimates, including independent rational inequalities for the smaller values of $`m`$. We also prove a finite comparison by varying the exponents of an exponential quadrature rule while keeping its last node fixed. This gives Theorem 2 and permits a reduction from arbitrary compact support to exactly $`m`$ sites. We include details of the known reductions to specify all hypotheses. We claim no priority for the two-site conclusion, the numerical candidates, the earlier classification, or the asymptotic coefficients.

## 2. A finite comparison for contacts

Write $`C=1/\lambda>0`$ for a trial level, and define

```math
R_\lambda(q)=\frac{\lambda}{\lambda+q^2},\qquad
 H(q)=R_\lambda(q)-F(q),\qquad
 g(x)=\mathbb{E}\min(x,X),\qquad G(\,\mathrm{d} x)=g(x)\,\mathrm{d} x .
```

The functions $`H`$ and $`T-C`$ have the same sign and the same positive zeros with multiplicities. Direct integration gives the useful identity of [6, 7]

```math
\int_0^\infty e^{-qx}\,\mathrm{d}(G-C\mu)(x)
     =\frac{1-F(q)}{q^2}-CF(q)=\frac{1+Cq^2}{q^2}\,H(q).\tag{1}
```

Thus a zero of order $`d`$ at $`s`$ matches integrals against $`G`$ and $`C\mu`$ of the $`d`$ functions $`x^j e^{-sx}`$, $`0\le j<d`$. If $`\mu`$ has $`k`$ sites $`x_i`$, applying $`\prod_i(\partial_q+x_i)^2`$ to the left gives the strictly positive integral of $`e^{-qx}\prod_i(x_i-x)^2`$ against $`G`$. Each operator is a derivative conjugated by an exponential. Rolle's theorem bounds the total multiplicity by $`2k`$. If $`k`$ sites meet $`2k`$ conditions in even blocks, these must be all the optima since $`H`$ is positive near zero and infinity.

**Lemma 3.** Let two laws have their transforms matching their respective $`R_\lambda`$ at the same positive centers with the same prescribed derivative orders totaling $`2k`$. If a law at parameter $`\eta`$ has $`k`$ sites, no other law can have parameter $`\lambda>\eta`$. Among laws with at most $`k`$ sites, the solution, if it exists, is unique.

**Proof.** The inverse theorem [6, §3.3] uses the transform of a sum of independent copies to show strict crossing of the mass at normalization. Here a two-law comparison also gives a one-sided bound when one law has extra sites. Write $`\sigma`$ for the first law and $`\mu`$ for the second. If $`\lambda>\eta`$, then

```math
R_\eta=(\eta/\lambda)R_\lambda+
                  (1-\eta/\lambda)R_\lambda R_\eta .
```

Consequently the transform of

```math
\sigma-(\eta/\lambda)\mu-(1-\eta/\lambda)\mu*\sigma
```

has the prescribed $`2k`$ zeros counting multiplicities and also vanishes at zero. Apply $`(\partial_q+x)^2`$ for every site $`x`$ of $`\sigma`$. The result is strictly negative since the first term disappears, the other contributions are nonpositive and the convolution charges points beyond the last site of $`\sigma`$. This contradicts repeated Rolle. Only the smaller-parameter law needs a bound on its support size. For equal parameters the difference of transforms has at most $`2k`$ exponential terms with distinct exponents, so $`2k`$ zeros force equality by the zero count below.
 ◻

### Holding the farthest node fixed

For increasing distinct real exponents use consecutive blocks

```math
e^{\lambda_j x},\ x e^{\lambda_j x},\ \ldots,\
                       x^{d_j-1}e^{\lambda_j x}.
```

A nonzero combination of $`n=\sum_j d_j`$ such functions has at most $`n-1`$ real zeros counted with multiplicity. Divide by the first exponential and differentiate $`d_1`$ times. This eliminates the first polynomial and preserves the degree of each other nonzero block. Induction and Rolle give the claim, with a polynomial as base case. Confluent evaluation matrices at increasing sites with successive derivative rows therefore have nonzero determinant. Its sign is positive. For distinct rows coalesce to the Wronskian at zero by positive divided differences. It is a confluent Vandermonde in increasing exponents, obtained by the same procedure from an ordinary Vandermonde. Finally coalesce rows within each required block and use nonsingularity. This is the extended Chebyshev property. We use classical ideas on moment spaces and quadrature deformation [12, 11, 13, 14, 15].

**Lemma 4.** If positive zeros of $`H`$ supply $`2k`$ conditions counting derivatives, then for some $`s>0`$ between the extreme selected centers, endpoints included, all $`k`$ Gaussian nodes for $`e^{-sx}\,\mathrm{d} G(x)`$ lie in $`[a,B]`$.

**Proof.** Use consecutive derivatives starting at order zero and take the exponents to be the negatives of the selected centers. Call this $`2k`$-function system $`V`$. Throughout the proof the measure $`G`$ is fixed.

**An initial positive rule.** By (1) the moments have a positive representation on $`[a,B]`$, namely $`C\mu`$. No representation on $`l<k`$ nodes is possible. A nonzero combination of the first $`2l+1`$ functions with double zeros there has strict constant sign elsewhere and cannot integrate to zero against $`G`$.

Append the next monomial times the last exponential and minimize its integral over positive measures on $`[a,B]`$ representing the first $`2k`$ moments. The first positive coordinate bounds mass, so the minimum exists and the extended moment cone is closed. Separate points directly below this minimum from the cone by unit normals nonnegative on the cone and take a limit. The resulting function in the enlarged span is nonnegative on $`[a,B]`$, vanishes on the minimizing support and has nonnegative last coefficient. Indeed each separating normal has positive last coefficient and its value at the minimizing vector lies between zero and the downward displacement. The function is nonzero by independence.

If it vanishes on $`k+1`$ support points, its $`2k`$ allowed zeros must be simple at both endpoints and double at all interior sites. Its last coefficient is then positive by the zero count for $`V`$. It would be negative immediately to the right of $`B`$ and eventually positive, a contradiction. Therefore the support has exactly $`k`$ nodes.

**Sign of the variation.** Let $`x_1<\cdots<x_k`$ be the nodes with weights $`w_i>0`$. The square matrix $`A`$ has columns $`V`$ and two rows at each node, for value and first derivative, in that order. Write $`p_j=\sum_{r\le j}d_r`$ for the last column of block $`j`$. The rectangular matrix

```math
D_{ij}=(-1)^{p_j}(A^{-1})_{p_j,2i}
```

has all minors of admissible sizes strictly positive. Jacobi's complementary minor identity contributes the sign $`(-1)^{\sum p_j+\sum 2i}`$ for the chosen indices. The complementary matrix has consecutive blocks in both directions. Its determinant is positive as above, and the signs cancel.

Let $`E_j`$ be the integral minus the rule on $`x^{d_j}e^{\lambda_j x}`$. Then $`e_j=(-1)^{p_j}E_j>0`$. Adjoin this test to $`A`$ as the last column and evaluate the enlarged system at any off-node point in a final row. Ordering the column crosses $`2k-p_j`$ columns. Ordering the row crosses entire pairs. Dividing by $`\det A`$ gives the Hermite interpolation error with sign $`(-1)^{p_j}`$ off the nodes. The interpolant lies in $`V`$, the error vanishes at the rule nodes and $`G`$ charges each open subinterval of the positive axis. Integration gives the strict sign.

**Deformation.** The implicit function theorem applies to the moment equations since their weight and node Jacobian is $`A^{\mathsf T}`$ with the derivative columns multiplied by $`w_i`$. Varying an exponent affects the errors only at the last column of its block, by exactness on the earlier ones. Differentiation therefore gives

```math
w_i\dot x_i=\sum_j D_{ij}e_j\dot\lambda_j .
```

If there is more than one exponent, choose

```math
h=\frac{\sum_j D_{kj}e_j\lambda_j}{\sum_j D_{kj}e_j},
       \qquad \dot\lambda_j=h-\lambda_j .
```

Then $`\dot x_k=0`$. For $`i<k`$ the ratio $`D_{ij}/D_{kj}`$ decreases strictly in $`j`$ by the two-row minors. Its covariance with $`h-\lambda_j`$ under weights proportional to $`D_{kj}e_j`$ is strictly positive, giving $`\dot x_i>0`$.

The motion continues for all finite times. The exponents remain in their original compact negative interval and differences decay exponentially, so distinct blocks cannot collide at a finite time. Weights are bounded by exactness on one exponential. Sites remain in $`[a,B]`$. A subsequential limit losing a weight or merging nodes is impossible by the argument excluding fewer than $`k`$ nodes. Thus the smooth vector field stays away from singularities on finite time intervals.

The extreme exponents converge monotonically to a common $`-s<0`$. Pass to a converging subsequence of rules. At each time the error function

```math
u\longmapsto\int e^{ux}\,\mathrm{d} G(x)-\sum_i w_i e^{u x_i}
```

has $`2k`$ zeros counting multiplicities between the extreme exponents. By repeated Rolle each derivative through order $`2k-1`$ has a zero in the same interval. Taking limits matches all moments through degree $`2k-1`$ at $`-s`$. No node is lost by the same double-zero argument. Absorb the exponential into the weights to get the stated Gaussian rule. With a single initial exponent this conclusion holds at once.
 ◻

**Corollary 5.** Under the hypotheses of Lemma 4, $`sa<\ell_k`$ and $`sB>b_k^{(0)}`$ for the resulting $`s`$. In particular $`B/a>\mathcal{L}_k`$.

**Proof.** In $`y=sx`$ the Gaussian rule for the weight $`g(y/s)e^{-y}`$ has nodes in $`[sa,sB]`$. For any of the positive weights below the extreme Gaussian nodes are the extremes of

```math
\frac{\int yP^2 w\,\mathrm{d} y}{\int P^2w\,\mathrm{d} y},
                         \qquad 0\ne P,\quad\deg P<k .
```

Indeed quadrature makes this a weighted average of the nodes and a cardinal polynomial selects each one. Multiplying the weight by a nonconstant monotone factor moves each quotient in the corresponding direction by strict covariance with $`y`$. Here $`g(y/s)`$ is nondecreasing, $`g(y/s)/y`$ nonincreasing, and each varies on an open interval. Compare with $`e^{-y}`$ for the maximum and $`ye^{-y}`$ for the minimum. We use the standard Laguerre normalization [16].
 ◻

## 3. A layout below the next lower bound

For this section abbreviate

```math
\ell=\ell_{m+1},\qquad u=b_{m+1},\qquad
 b=b_m,\qquad v=b_{m+1}^{(0)},\qquad \beta=33/50 .
```

**Lemma 6.** For $`m\ge2`$ we have $`\ell<1`$, $`b<u\le4m`$, $`v\le4m`$, and $`v-b>1`$. Consequently

```math
\frac{b}{\ell(1-\beta\ell/(m\pi))}
                    <\frac v\ell=\mathcal{L}_{m+1}.
```

**Proof.** Use interlacing and $`L_3^{(1)}(1)<0`$ for the first bound. The Jacobi matrix of order $`m+1`$ has diagonal $`2j+\alpha+1`$ for $`0\le j\le m`$ and off-diagonal $`\sqrt{j(j+\alpha)}`$ between indices $`j-1`$ and $`j`$. For $`\alpha=0,1`$ its interior row sums are bounded by $`4j+4`$ and the first row sum is smaller than $`4m`$. The last row sum is at most $`3m+5/2`$, which suffices for $`m\ge3`$. For $`m=2`$ the last row sum at $`\alpha=0`$ is seven. For $`\alpha=1`$ one checks $`L_3^{(1)}(8)<0`$ and $`(L_3^{(1)})'<0`$ on $`[8,\infty)`$.

Since $`(L_{m+1}^{(0)})'=-L_m^{(1)}`$, $`b`$ is the largest critical point of $`P=L_{m+1}^{(0)}`$. For its zeros $`y_i<v`$ the Laguerre equation at $`v`$ gives

```math
\sum_i\frac1{v-y_i}=\frac{P''(v)}{2P'(v)}
                           =\frac{v-1}{2v}<\frac12.
```

Thus each $`v-y_i>2`$. If $`v-b\le1`$ then
$`1/(v-b)=\sum_i 1/(b-y_i)<2\sum_i1/(v-y_i)<1`$ by $`P'(b)=0`$, a contradiction. The final claim follows from $`v\beta\ell/(m\pi)<4\beta/\pi<1`$.
 ◻

### A positive rule for a signed weight

Following [7, 9], introduce a frequency $`\nu`$ and set

```math
W_\nu(f)=\int_0^\infty f(y)y e^{-y}\operatorname{sinc}(\nu y)\,\mathrm{d} y,\qquad
 \operatorname{sinc} z=\frac{\sin z}{z},\quad\operatorname{sinc} 0=1.
```

Use $`0\le\nu\le\beta/m`$. The elementary inequalities

```math
1-z/\pi\le\operatorname{sinc} z\le1\qquad (z\ge0)\tag{2}
```

follow by maximizing $`(z-\sin z)/z^2`$. Its derivative has the sign of $`2\sin z-z(1+\cos z)`$, positive on $`(0,\pi)`$ by $`\tan(z/2)>z/2`$ and negative on $`(\pi,2\pi)`$. Beyond $`2\pi`$ use $`1/z+1/z^2<1/\pi`$.

For a nonzero polynomial $`P`$ of degree less than $`m`$, ordinary Gauss–Laguerre quadrature for $`W_0`$ and (2) give

```math
\begin{aligned}
 W_\nu(P^2)&\ge (1-\nu b/\pi)W_0(P^2)>0,\\
 W_\nu(yP^2)&\ge W_0(y(1-\nu y/\pi)P^2)
 \ge\ell(1-\nu\ell/\pi)W_0(P^2)
 \ge\ell(1-\nu\ell/\pi)W_\nu(P^2).
\end{aligned}
```

The first line uses $`m`$ nodes. The second uses $`m+1`$ nodes since the polynomial in the middle can have degree $`2m`$. At these nodes $`y\in[\ell,u]`$ and

```math
y(1-\nu y/\pi)-\ell(1-\nu\ell/\pi)
                =(y-\ell)(1-\nu(y+\ell)/\pi)\ge0
```

by $`\nu(u+\ell)\le2.97<\pi`$.

For the other extreme, $`(y-b)(\operatorname{sinc}(\nu y)-\operatorname{sinc}(\nu b))\le0`$. Indeed $`\operatorname{sinc}`$ decreases on $`[0,\pi]`$, $`\nu b\le2.64`$, and $`\operatorname{sinc}(2.64)>1/(2\pi)`$ by the cubic sine bound at $`\pi-2.64`$. For $`z\ge\pi`$ either $`z\le2\pi`$ and $`\sin z\le0`$, or $`\operatorname{sinc} z\le1/(2\pi)`$. Hence

```math
W_\nu((y-b)P^2)\le\operatorname{sinc}(\nu b)W_0((y-b)P^2)\le0.
```

Thus $`W_\nu(PQ)`$ is an inner product on degrees below $`m`$. Define the symmetric operator $`J`$ on this space by $`\langle JP,Q\rangle=W_\nu(yPQ)`$. Its spectral measure at the constant one gives $`m`$ distinct nodes $`x_i`$ with positive weights $`w_i`$, since $`J^j1=y^j`$ for $`j<m`$ makes $`1`$ cyclic. Pairing those powers, and using $`\langle J y^{m-1},y^{m-1}\rangle`$ at the last degree, proves exactness through $`2m-1`$. The Rayleigh bounds give

```math
\ell(1-\nu\ell/\pi)\le x_1<\cdots<x_m\le b .\tag{3}
```

Simplicity and continuity of the moments imply continuous dependence of these nodes and weights on $`\nu`$.

### Normalization at every integer

Set $`p_i=\nu^2 w_i e^{x_i}`$. By the Laplace transform of $`\nu\sin(\nu y)`$ the resulting transform agrees with $`\nu^2/(\nu^2+q^2)`$ through derivative order $`2m-1`$ at $`q=1`$ when $`\nu>0`$. The total mass is continuous and zero at $`\nu=0`$. We show it exceeds one at $`\nu=\beta/m`$.

Let $`d=m/2`$ and let $`P`$ be the Taylor polynomial of $`e^y`$ of degree $`2m-1`$ about $`d`$. The even-order remainder gives a global minorant. Apply it to the positive discrete rule before invoking polynomial exactness, as in [9].

```math
\sum p_i\ge\nu^2 W_\nu(P)=\nu\int_0^\infty P(y)e^{-y}\sin(\nu y)\,\mathrm{d} y .
```

Replacing $`P`$ by $`e^y`$ on $`[0,d]`$ gives $`1-\cos(\nu d)`$ with error at most $`\Delta=(\nu d)^2e^d d^{2m}/(2(2m)!)`$. On $`[d,\infty)`$ the integral is exactly

```math
\operatorname{Im}\left(\nu e^{i\nu d}
             \sum_{j=0}^{2m-1}(1-i\nu)^{-j-1}\right)
       =\cos(\nu d)-(1+\nu^2)^{-m}\cos(\nu d+2m\arctan\nu).
```

The final angle lies between $`5\beta/2-2\beta^3/(3m^2)>1.602`$ and $`5\beta/2=1.65`$, so its cosine is below $`-0.03`$ by $`\pi<22/7`$ and the cubic sine bound. Also $`(1+\nu^2)^{-m}\ge1-\beta^2/2>0.78`$. The sequence $`e^{m/2}(m/2)^{2m}/(2m)!`$ decreases from $`e/24`$ at $`m=2`$ since its successive ratio is at most $`e^{5/2}(2m+2)/(16(2m+1))<1`$. Hence $`\Delta\le(0.33)^2 e/48<0.007`$. This proves the strict crossing.

At an intermediate $`\nu`$ the rule defines a probability law. The $`2m`$ matched conditions give a global optimum at $`q=1`$ of exact order $`2m`$ by the finite zero count. Its span is bounded by the middle expression of Theorem 2 by (3). Lemma 3 gives uniqueness, including uniqueness of the positive crossing within the construction. To infer the bound for distinct optima we next justify splitting this contact.

## 4. Why more launch sites cannot help

Allow an arbitrary compact law separated from zero. Relax the optimization requirement to interpolation. For some $`\lambda>0`$ and distinct $`s_j>0`$, require $`H`$ to vanish to order at least $`2h_j`$ at $`s_j`$ for positive integers $`h_j`$ with $`\sum h_j=m`$. No sign away from the prescribed points is imposed. Denote the infimum of spans by $`R_m^*`$. It bounds below the infimum for any class of Theorem 1. The preceding construction and Lemma 6 give $`R_m^*<\mathcal{L}_{m+1}`$.

**Lemma 7.** The relaxed infimum is attained. Each minimizing law has exactly $`m`$ sites. Its prescribed orders are exact and account for all positive zeros of $`H`$.

**Proof.** Normalize $`a=1`$ and take a minimizing sequence with $`B`$ bounded by some $`B_0<\mathcal{L}_{m+1}`$. Each prescribed $`s`$ is stationary, so

```math
s\frac{\mathbb{E} Xe^{-sX}}{F(s)}=2(1-F(s)).
```

Thus $`s<2`$. It is uniformly bounded away from zero since the two sides divided by $`s`$ are $`\mathbb{E} X+O_{B_0}(s)`$ and $`2\mathbb{E} X+O_{B_0}(s)`$ and $`\mathbb{E} X\ge1`$. Consequently $`\lambda=s^2F(s)/(1-F(s))`$ stays in a compact positive interval. Extract a weakly convergent subsequence along which $`\lambda`$ and the ordered list of contacts, repeated with their multiplicities, also converge. The transforms and their fixed derivatives converge locally uniformly. By repeated Rolle, merging zeros yield the sum of their multiplicities as a lower bound on the limiting order. The limiting support lies in $`[1,R_m^*]`$ and must include both endpoints by minimality. The argument applies to every such subsequential limit.

The analytic $`H`$ is positive near zero and infinity since $`H(q)=q\mathbb{E} X+O(q^2)`$ at zero and $`F(q)\le e^{-q}`$ at infinity. Its positive zeros therefore have finite even total multiplicity. Any excess over $`2m`$ would force span above $`\mathcal{L}_{m+1}`$ by Corollary 5. Thus the assigned contacts are exact and globally minimizing.

A single site is impossible by the finite zero count, so $`R_m^*>1`$. Fix the contact locations and $`\lambda`$. The $`2m`$ integrals defining the contact conditions give a vector in the convex hull of the evaluation curve $`V(x)`$ on $`[1,R_m^*]`$. Here $`V`$ consists of the corresponding exponential blocks from Section 2. The hull has full dimension since $`1`$ and the functions of $`V`$ are independent. If the vector were interior, the hull would contain a ball of some radius $`\delta>0`$ about it. Trimming the right endpoint by $`\epsilon`$ changes every support function in a unit direction by at most the modulus of continuity of $`V`$ at $`\epsilon`$. For a modulus below $`\delta`$ the vector would still lie in the trimmed hull, contradicting minimality.

A supporting affine functional gives a nonzero member of the span of $`1,V`$, nonnegative on the interval and zero on the entire support. It has at most $`2m`$ zeros counted with multiplicity. Interior zeros count at least twice. Hence there are at most $`m+1`$ sites, and at least $`m`$ by the finite zero count.

For $`m+1`$ sites, let the right endpoint vary. Fix the left endpoint, $`\lambda`$ and all but one contact center. Solve normalization and the $`2m`$ contact equations in the $`m+1`$ weights, $`m-1`$ interior positions and one moving center. Its Jacobian column vanishes except at the highest derivative row for that center, where it is nonzero by exact order. Delete that row and column. The remaining matrix, up to signs and nonzero factors from weights, evaluates the constant and the $`2m-1`$ remaining test functions at the sites, with first derivatives at the interior ones. It is invertible by the extended Chebyshev property. The implicit function theorem permits a small decrease of the right endpoint with positive weights and ordered sites, a contradiction.
 ◻

**Splitting.** We recall the argument of [8, 9]. In any saturated $`m`$-site layout split each center $`s_j`$ into $`h_j`$ double points with small distinct offsets. Keep $`\lambda`$ fixed. Use the $`m`$ masses, $`m`$ positions and the first center as unknowns for normalization and all $`2m`$ conditions. Within a block use consecutive prefix divided differences, listing each point twice. They extend analytically through coalescence by the integral formula for divided differences, and at coincidence give derivatives divided by factorials. The moving center column again has only its last row nonzero in that block. The remaining $`2m`$ rows, including normalization, form a nonsingular confluent evaluation at the $`m`$ sites. The implicit function theorem permits the split. The weights stay positive and the finite zero count gives exactly the prescribed global optima. The argument also permits partial splitting.

Applying this first to the normalized sine rule and then to a relaxed minimizer proves the claimed upper bound and $`D_m=R_m^*`$. Applying Corollary 5 to a relaxed minimizer gives the strict lower bound.

**Smooth laws on a single interval.** Take a separated $`m`$-site layout arbitrarily close to the infimum. Replace each atom at $`x_i`$ by the law of $`x_i+\epsilon Z`$, where $`Z`$ has a fixed smooth bump density on $`[-1,1]`$. Mix in a fraction $`\epsilon^2`$ of a smooth density positive on a slightly larger open interval containing the original support and flat at both endpoints. The transforms and their derivatives depend smoothly on the parameters through $`\epsilon=0`$. The same invertible Jacobian in masses, positions and one center preserves the $`m`$ double contacts and normalization. Choose the enlarged interval with ratio below $`\mathcal{L}_{m+1}`$. For sufficiently small $`\epsilon`$ it contains all the perturbed bumps. No excess zeros are possible by parity and Corollary 5, so the contacts are again all the optima. Let the enlargement tend to zero. Bump approximations for related problems appear in [5, 6].

**Asymptotic consequence.** The classical Laguerre zero estimates [16, §18.16(iv)] give

```math
\ell_m=\frac{j_{1,1}^2}{4m}+O(m^{-2}),\qquad
 b_m^{(0)}=4m+2^{4/3}\alpha_1 m^{1/3}+O(1).
```

The first estimate also follows by expanding $`L_m^{(1)}(z/m)/(m+1)`$ in its finite series. On bounded $`z`$ intervals its difference from $`J_1(2\sqrt z)/\sqrt z`$ is $`O(m^{-1})`$, since the multiplier of the $`k`$th term is $`\prod_{i=0}^{k-1}(1-i/m)`$ up to degree $`m`$ and zero thereafter, differing from one by at most $`k^2/m`$. The limiting first zero is simple. Using both ends of $`\mathcal{L}_m<D_m<\mathcal{L}_{m+1}`$ proves Theorem 2.

## 5. Two possible contact patterns

We give the variational argument of [8, lines 1115–1185] and [9, lines 74–111]. Let $`G_0=F-R_\lambda=-H`$. At a relaxed minimizing layout it is nonpositive on the positive axis and has zeros of exact orders $`2b_j`$ at the $`k`$ distinct centers $`s_j`$, with $`\sum b_j=m`$. Order the sites $`x_1<\cdots<x_m`$ and write $`p_i`$ for their probabilities.

Suppose $`k\ge3`$. Keep $`\lambda`$ and $`x_1`$ fixed and use $`x_m`$ as a free parameter. Solve for all $`m`$ masses, $`m+1-k`$ interior positions and all $`k`$ centers. There are enough interior positions since $`m+1-k\le m-2`$. Removing the highest equation of each block leaves $`2m+1-k`$ equations including normalization. The corresponding columns are the $`m`$ exponentials and $`q e^{-x_iq}`$ at each selected interior site, up to nonzero factors. Evaluate them at zero for normalization and at the centers with multiplicities $`2b_j-1`$. This matrix is nonsingular by the extended Chebyshev property. The $`k`$ deleted pivots are nonzero by exact order. The implicit function theorem allows a small decrease of $`x_m`$, a contradiction.

Suppose $`k=2`$ with slower center $`s`$ of order $`2b`$, $`b\ge2`$, and faster center $`f`$ of order $`2(m-b)`$. Fix $`x_1,\lambda`$ and split the slow cluster into double points at $`s(\sigma)+\sigma d_i`$, $`1\le i\le b`$, with the $`d_i`$ distinct and symmetric about zero. With the divided differences of Section 4 there is a locally unique analytic solution in all masses, all positions except $`x_1`$, and both centers. Deleting the highest rows of the two blocks gives the same invertible evaluation matrix as above, now including the site derivative at $`x_m`$. Permuting the split points preserves the system, so uniqueness makes the branch even in $`\sigma`$.

Write $`P(q)=[\sigma^2]G_0(q)`$ on this branch. It has zeros at $`0,s,f`$ of orders at least $`1,2b-2,2(m-b)-1`$, respectively. In fact,

```math
P^{(2b-2)}(s)=-\frac{\sum_i d_i^2}{2b(2b-1)}G_0^{(2b)}(s)>0
```

with the derivative on the right taken at the original layout. To see this, factor the perturbed function near $`s`$ by
$`\prod_i(q-s(\sigma)-\sigma d_i)^2`$. The analytic quotient at the original center is $`G_0^{(2b)}(s)/(2b)!`$. Joint analyticity follows by the Cauchy integral formula on a fixed small circle enclosing the split roots. At order $`\sigma^2`$ the motion of the center changes only terms starting at degree $`2b-1`$ in $`q-s`$. The displayed coefficient follows by expanding the product. The faster center likewise moves by $`O(\sigma^2)`$.

By evenness, $`P`$ is a combination of $`m`$ exponentials and the $`m-1`$ site derivatives just described. The $`2m-2`$ assigned zeros exhaust its allowance. Thus $`P`$ is positive between zero and $`s`$ and negative for negative $`q`$. The coefficient of $`q e^{-x_m q}`$ must be nonzero by the zero count without that term. As $`q\to-\infty`$ this term dominates. The coefficient is $`-p_m[\sigma^2]x_m`$, so $`[\sigma^2]x_m<0`$. This split reduces the span, a contradiction.

The remaining alternatives are a single contact of order $`2m`$, or a slower double contact and a faster contact of order $`2m-2`$. In the latter case rescale the faster center to one and denote the slower by $`s\in(0,1)`$.

**The endpoint condition.** Put $`a=x_1`$ and $`B=x_m`$. The following formulation of the condition in [8] will be useful. Let

```math
V=\operatorname{span}\{e^{-x},xe^{-x},\ldots,x^{2m-4}e^{-x},e^{-sx}\}.
```

There is a unique $`U\in V`$ interpolating one at $`a,B`$ and interpolating one with zero derivative at each interior site. These are $`2m-2`$ conditions in a Chebyshev system. Put $`h=1-U`$. At a minimizing pair of contacts,

```math
\mathbb{E}[Xh'(X)]=0 .\tag{4}
```

Indeed vary $`a`$ keeping $`\lambda`$ fixed. The preceding two-block Jacobian permits solving in all masses, all other sites and both centers. After deleting the highest equation at each center, their variations make no contribution to the remaining equations. At the original layout these are the integrals of $`V`$ and the constant, with the targets differentiated as well. Equivalently, for every fixed test $`\phi`$ in the span of $`1,V`$ we have

```math
\sum_i \dot p_i\phi(x_i)+\sum_i p_i\dot x_i\phi'(x_i)=0.
```

At a local minimum $`\dot B/B=\dot a/a\ne0`$ when $`a`$ is the parameter. Taking $`\phi=h`$ leaves only the two endpoint derivatives and gives (4).

## 6. An obstruction to endpoint balance

We now rule out the second alternative. The endpoint test $`h`$ above is the determinant test of [8, lines 1143–1174] up to scale. A related interpolation of the constant with double conditions at every site is used for normalization in [6, §3.3]. In our case the interpolation error changes sign at the two endpoints. The measure $`G`$ in (1) incorporates the same launch law as the quadrature rule. This dependence produces a useful sign that would be unavailable for a general quadrature weight.

Write $`M=\mathbb{E} X`$, $`P(x)=\Pr(X\le x)`$ and $`r_0(x)=\mathbb{E}[X\mathbf 1_{\{X\le x\}}]`$. Then

```math
g(x)=r_0(x)+x(1-P(x)),\qquad
            g(x)-xg'(x)=r_0(x)\quad\text{almost everywhere}.
```

**Lemma 8.** For a two-contact law as at the end of Section 5, the distributional inequality

```math
P(x)(M-a/2)\le 2(x-a/2)\qquad (x\ge a)\tag{5}
```

implies the strict inequality

```math
C\mathbb{E}[Xh'(X)]\ \ge\ \frac{a^3}{6(M-a/2)}>0 .
```

**Proof.** The zeros specified for $`h`$ exhaust its allowance in the span of $`1,V`$. Since $`h`$ tends to one at infinity, it is positive to the left of $`a`$ and to the right of $`B`$ and nonpositive on $`[a,B]`$. Also $`h'\in V`$ has its $`2m-3`$ allowed zeros at the interior sites and between successive sites by Rolle. All are simple. In particular $`h`$ increases from zero to one on $`[B,\infty)`$, giving $`U\ge0`$ on $`[a,\infty)`$.

The derivative $`h''\in V`$ need not have one fewer allowed zero than $`h'`$. To check its sign near the origin, first count $`2m-4`$ zeros strictly between the zeros of $`h'`$. There is another beyond the last one since $`h'`$ is positive there and tends to zero. These exhaust the $`2m-3`$ allowed zeros of $`h''`$. Since $`h'`$ rises through its first simple zero, $`h''>0`$ on $`[0,a]`$. This argument includes $`m=2`$.

The functions $`U,xU,xh'`$ all lie in the contact space, with one more available power at each center than in $`V`$. By (1) and integration by parts,

```math
\begin{aligned}
 \int_0^\infty U g\,\mathrm{d} x&= C,\qquad
 \int_0^\infty xU g\,\mathrm{d} x= CM,\\
 C\,\mathbb{E}[Xh'(X)]&=\int_0^\infty x h'g\,\mathrm{d} x
     = 2C-\int_0^\infty U r_0\,\mathrm{d} x .
 \end{aligned}\tag{6}
```

Indeed integrate $`-xU'g`$ and use $`g+xg'=2g-r_0`$. The boundary terms vanish by exponential decay and $`g(0)=0`$.

On $`[0,a]`$ we have $`g(x)=x`$. Convexity and $`h(a)=0`$ imply that $`h(x)/(a-x)`$ is nonincreasing on $`[0,a)`$. Hence $`x h(x)\ge(a-x)h(a-x)`$ for $`0<x<a/2`$. Pairing $`x`$ with $`a-x`$ yields

```math
\int_0^a(x-a/2)U g\,\mathrm{d} x
  =\frac{a^3}{12}-\int_0^a(x-a/2)xh(x)\,\mathrm{d} x
  \ \ge\ \frac{a^3}{12}.
```

For $`x>0`$, $`r_0(x)\le P(x)g(x)`$ follows from $`r_0(x)\le xP(x)`$. Since $`r_0`$ vanishes below $`a`$ and $`U\ge0`$ above $`a`$, (5) gives

```math
\int_0^\infty U r_0\,\mathrm{d} x
       \le \frac{2}{M-a/2}\int_a^\infty (x-a/2)U g\,\mathrm{d} x
       \le 2C-\frac{a^3}{6(M-a/2)} .
```

Apply (6).
 ◻

It remains to verify (5) at any putative minimum. The next two sections do so with bounds on the scale of the sites, without solving for the competing pair of contacts.

## 7. Bounds on the scale of a competing law

Suppose a relaxed minimizer has the two contacts above. Let $`\nu=\sqrt\lambda`$, so $`C=1/\nu^2`$. For $`m\ge3`$, compare just its fast contact with the normalized $`(m-1)`$-site law of Section 3. If $`\nu_{m-1}`$ denotes the latter frequency, Lemma 3 gives

```math
\nu\le\nu_{m-1}<0.66/(m-1),\qquad a<\ell_{m-1}.\tag{7}
```

For the last inequality apply Corollary 5 to the fast block alone, so the quadrature exponent is one. We use terminating decimals as exact rationals throughout the proof.

Here are additional estimates, proved by finite arithmetic in Section 8:

```math
\nu_2<0.235,\quad \nu_3<0.155,\quad \nu_4<0.125,\qquad
 D_2<3.7,\quad D_3<8.2 .\tag{8}
```

**Lemma 9.** For each $`m\ge3`$ there is a $`k\ge e\nu/2`$ such that

```math
\begin{array}{c|cc}
 & kB\le b_* & ka\le c_*\\ \hline
 m=3 &3.15&0.384\\
 4\le m\le5 &4&0.22\\
 m\ge6 &4.36&0.12
\end{array}
```

For $`m=3`$ we can take $`ka=0.384`$ exactly.

**Proof.** For $`m=3`$ we first prove $`\nu a<0.282`$. If $`\nu\le0.22`$, use $`a<\ell_2=3-\sqrt3<1.268`$. Otherwise put $`w=(1+\nu^2)^{-1}`$ and write $`\mathbb{E}_1`$ for the tilted expectation with density $`e^{-X}/F(1)`$ relative to $`\mu`$. The fast contact through derivative order three gives moments
$`2w,8w^2-2w,48w^3-24w^2`$. Thus

```math
\begin{aligned}
 \mathbb{E}_1[(X-1.2)(X-4.3)^2]
      &=48w^3-102.4w^2+77.22w-22.188<0.
\end{aligned}
```

Indeed the derivative of the cubic has negative discriminant and the cubic is negative at $`0.954>w`$. Hence $`a<1.2`$ and (8) proves the claim. We can use $`k=0.384/a`$ since $`e/2<1.36`$ and $`1.36\cdot0.282<0.384`$. Then $`kB=0.384 D_3<3.15`$.

In the other rows take $`k=1.36\nu`$. For $`4\le m\le10`$ use the following rational bounds.

```math
\begin{array}{rcccc}

m & \ell_{m-1}< & b_m< & \ell_{m+1}> & \nu<\\
\hline
4 &0.936&10.954&0.617&0.155\\
5 &0.744&14.261&0.527&0.125\\
6 &0.618&17.646&0.461&0.132\\
7 &0.528&21.093&0.409&0.110\\
8 &0.462&24.586&0.368&0.66/7\\
9 &0.410&28.119&0.334&0.0825\\
10&0.369&31.683&0.306&0.66/9\\

\end{array}
```

The last column follows from (7) and (8). For entries $`A,b,l`$ in the first three bound columns, the exact signs are

```math
L_{m-1}^{(1)}(A)<0,\quad
 (-1)^j L_j^{(1)}(b)>0\ (0\le j\le m),\quad
 L_j^{(1)}(l)>0\ (0\le j\le m+1).
```

They follow by $`L_0^{(1)}=1`$, $`L_1^{(1)}=2-x`$ and
$`jL_j^{(1)}=(2j-x)L_{j-1}^{(1)}-jL_{j-2}^{(1)}`$.
Interlacing gives the asserted bounds. Substitute the table into

```math
ka<1.36\nu A,\qquad
  kB=ka D_m<\frac{1.36\nu A b}{l(1-0.66 l/(3.14m))}
```

by Theorem 2, using $`\ell_{m+1}<1`$ and monotonicity of the denominator in this range.

For $`m\ge11`$ we have $`\ell_{m-1}<(6/5)\ell_{m+1}`$. Indeed $`Y_n(x)=x e^{-x/2}L_n^{(1)}(x)`$ satisfies
$`Y_n''+((n+1)/x-1/4)Y_n=0`$.
On $`0<x\le\ell_{m+1}<1`$ the potential for $`f(x)=Y_{m-1}(6x/5)`$ exceeds that for $`j(x)=Y_{m+1}(x)`$ by
$`(m/5-2)/x-11/100>0`$. If $`f`$ has no earlier positive zero, the Wronskian $`f'j-fj'`$ decreases strictly from zero and is nonnegative at the last endpoint, an impossibility.

Use $`b_m\le4(m-1)`$ from Lemma 6 at $`m-1`$, and $`\ell_{m+1}<0.31`$ by interlacing and $`L_{11}^{(1)}(0.31)<0`$. Thus $`ka<1.36\cdot0.066<0.12`$ by (7) and $`\ell_{m-1}<1`$, while

```math
kB<\frac{1.36\cdot0.66\cdot4\cdot1.2}
                {1-0.66\cdot0.31/(11\cdot3.14)}<4.36 .
```

 ◻

### Bounding the distribution function

**Lemma 10.** Every putative two-contact minimizing law satisfies (5).

**Proof.** Let $`a\le x\le B`$ and $`p=P(x)`$. Then $`M\le px+(1-p)B`$. For $`m=2`$ set $`w=x/a\ge1`$ and use $`B/a<3.7`$. The desired inequality follows from

```math
p(3.2-p(3.7-w))\le 2w-1.
```

The right side increases faster in $`w`$ and at $`w=1`$ the left side is at most $`3.2^2/(4\cdot2.7)<1`$ by completing the square.

For $`m\ge3`$, let $`k,b_*,c_*`$ be as in Lemma 9. Write

```math
z=\sqrt p,\quad y=kx,\quad c=ka,\quad b=kB .
```

Since $`H\ge0`$ everywhere by Lemma 7,

```math
e^{-2}p\le F(2/x)\le\frac{\nu^2}{\nu^2+4/x^2}
                               \le \nu^2 x^2/4.
```

In particular $`y\ge\max(z,c)`$. By the bound on $`M`$ it suffices to show

```math
bz^2(1-z^2)+(1-z^2/2)c\ \le\ (2-z^4)y .\tag{9}
```

For $`c_*\le z\le1`$ it suffices to bound below

```math
J(z)=(2-z^4)z-b_*z^2(1-z^2)-(1-z^2/2)c_* .
```

For each of the three rows in Lemma 9, split $`[c_*,1]`$ at $`0.50,0.60,0.67,0.75`$. The table lists the least degree-five Bernstein coefficient of $`J`$ on each successive subinterval, multiplied by $`1000`$ and rounded down.

```math
\begin{array}{c|rrrrr}
 (b_*,c_*)&1&2&3&4&5\\ \hline
 (3.15,0.384)&7&42&81&127&211\\
 (4,0.22)&26&17&20&44&120\\
 (4.36,0.12)&46&19&18&33&103
 \end{array}
```

For example on $`[l,u]`$ these coefficients are those of
$`(1+t)^5J((l+ut)/(1+t))`$ divided by the corresponding binomial coefficients $`\binom5i`$. They are all positive, proving (9).

If $`0\le z<c_*`$ and $`m\ge4`$, divide the left side of (9) by $`y`$. It is at most
$`b_*z+1-z^2/2\le 2-z^4`$, since $`b_*c_*<1`$ and $`z^2<1/2`$.
For $`m=3`$ use $`c=c_*`$ and $`y\ge c_*`$. The difference

```math
b_*z^2(1-z^2)+(1-z^2/2)c_*-(2-z^4)c_*
```

is increasing as $`z`$ runs from zero to $`c_*`$, since
$`2b_*-c_*-4(b_*-c_*)c_*^2>0`$. Its endpoint value is $`-J(c_*)<0`$.

Finally (5) is immediate when $`x>B`$ since $`M\le B`$.
 ◻

**Conclusion of the main proof.** Lemmas 8 and 10 contradict (4). Hence a relaxed minimizing law has one contact of order $`2m`$. After rescaling to center one it is unique by Lemma 3. For normalized minimizing sequences the compactness argument in Lemma 7 applies to each subsequence, giving the same limit with nearest distance one. Thus the entire sequence converges. The limiting law has only one optimal rate, proving nonattainment and Theorem 1, subject only to the finite estimates (8).

## 8. Finite estimates by rational arithmetic

We prove (8). The moment recurrence and the two shifted Hankel tests below also occur in the upper bounds for four to ten sites in [8, lines 1045–1114]. We use them here with coarser endpoints and evaluate the exponential sums by a finite recurrence. Use the $`n`$-node rules of Section 3 at the indicated frequencies $`0<\nu\le0.66/n`$ before imposing mass one. Put $`w=(1+\nu^2)^{-1}`$. The normalized functional $`(1+\nu^2)W_\nu`$ has moments

```math
u_0=1,\quad u_1=2w,\qquad
       u_j=jw\{2u_{j-1}-(j-1)u_{j-2}\}\quad(j\ge2)\tag{10}
```

by the generating function $`(1+\nu^2)/((1-z)^2+\nu^2)`$ in exponential series. The normalized discrete rule has moments $`v_j=u_j`$ through degree $`2n-1`$. To get its subsequent moments solve

```math
\sum_{i=0}^{n-1} u_{k+i}d_i=u_{k+n}
                      \qquad (0\le k<n).
```

The system is positive definite by Section 3. The monic polynomial $`x^n-\sum_{i<n}d_i x^i`$ vanishes at the nodes by exactness against all lower powers and the ordinary Vandermonde determinant. Thus $`v_j=\sum_{i<n}d_i v_{j-n+i}`$ for $`j\ge 2n`$.

The physical mass $`\sum_i p_i`$ of the unnormalized layout is the integral of $`(1-w)e^x`$ against the normalized discrete rule. In particular it is greater than
$`S=(1-w)\sum_{j=0}^{32}v_j/j!`$.
For the two rows marked with a star in the next table, it is also at most $`S+2(1-w)v_{33}/33!`$. Indeed all nodes are below eight by (3) and $`b_3<8`$, so the omitted positive series is bounded by twice its first term. The following inequalities follow from the displayed rational operations. In starred rows the upper comparison includes the error.

```math
\begin{array}{cc|cc}
 n&\nu&\text{lower bound for }S&\text{upper bound}\\ \hline
 2&0.230&0.973&0.974^*\\
 2&0.235&1.0007&1.0008\\
 3&0.140&0.883&0.884^*\\
 3&0.155&1.019&1.020\\
 4&0.125&1.149&1.150
 \end{array}
```

By continuity and uniqueness the normalizing frequencies lie between the corresponding endpoints for $`n=2,3`$, and below $`0.125`$ for $`n=4`$. This gives the first three claims.

To bound the nodes for all frequencies in the two brackets, let $`H=(u_{i+j})`$, $`K=(u_{i+j+1})`$ with indices $`0\le i,j<n`$. For each row below, the leading principal minors of $`K-lH`$ and $`bH-K`$ are positive throughout. For a minor of size $`j`$ use Bernstein coefficients of degree $`j^2`$ in $`w`$ on the indicated interval. This degree suffices by (10) since every determinant term has degree at most $`j^2`$. We give the least coefficients for each size times $`1000`$, rounded down. Write $`w(t)=1/(1+t^2)`$.

```math
\begin{array}{ccrr|cc}
 n&\text{range of }w&l&b& K-lH&bH-K\\ \hline
 2&[w(0.235),w(0.230)]&1.18&4.30&(715,20)&(2400,5)\\
 3&[w(0.155),w(0.140)]&0.90&7.36&(1053,2239,313)&(5398,32236,3734)
\end{array}
```

Consequently all Rayleigh quotients lie strictly between $`l`$ and $`b`$, including all nodes. By splitting these layouts as in Section 4, $`D_2<4.30/1.18<3.7`$ and $`D_3<7.36/0.90<8.2`$, as required. This completes the proof.  ◻

### Numerical values after the comparison

The characterization gives the following values. The entries are strict lower endpoints. Adding $`10^{-40}`$ to each gives a strict upper endpoint. The table is not an input to the proof.

```math
\begin{array}{rl}

m & D_m \text{truncated to forty decimal places}\\
\hline
2 & 3.6158092505387966303994182342375811567118 \\
3 & 8.0618187645419395633864335198500966461422 \\
4 & 14.3942606448978434155900059371480771592309 \\
5 & 22.6529299165965638341733896045405486481771 \\
6 & 32.8669063119464291926997300035964953501522 \\
7 & 45.0583593959919010175824806228759770756446 \\
8 & 59.2447929629447992690678286779795110241978 \\
9 & 75.4404168052020969895319444302883653294845 \\
10 & 93.6570264559286326189946353592505561125101 \\

\end{array}
```

The independent program `digits.js` uses the same moment identities but bounds every arithmetic operation between adjacent or more distant integer multiples of $`10^{-360}`$. It takes proposed positive brackets for $`\nu_m`$ of width $`10^{-98}`$ inside $`(0,0.66/m)`$. At both endpoints it encloses the physical mass by the preceding recurrence through degree $`300`$, allowing twice the term of degree $`301`$ as a tail bound because $`x_i\le4m<302/2`$. The two masses straddle one strictly.

Next it encloses the entries of $`K-xH`$ over the whole frequency bracket at both ends of a proposed interval of width $`10^{-45}`$ for the smallest node. At the lower end elimination has all pivots positive. At the upper end the last is negative and all predecessors are positive. Thus at the lower end the matrix is positive definite, while at the upper it has a negative direction. This traps the least generalized eigenvalue. For the largest node the calculation uses $`xH-K`$ and reverses the two signs of the last pivot. Finally it compares the ratio using opposite endpoints and exact integer multiplication. The output is consistent with the earlier two- and three-site enclosures [8].

## 9. Scope and reproducibility

The threshold can be evaluated at any fixed $`m`$ using the unique positive normalization in Section 3 and the ratio of its extreme nodes. The proof excludes a minimizing pair of contacts. It does not require a conclusion about monotonicity along a family of larger spans. It assumes independent launch positions including at the first attempt, fixed diffusivity and instantaneous resets. A penalty after each reset changes the moment equations.

The supplementary file `verify.js` reproduces the finite rational comparisons using integer numerators and denominators, including all entries of the Bernstein tables. It has no external dependencies. The finite tests verify numerical inequalities in the argument. The proof of the analytic statements is given in the text. The analytic proof has not been verified end to end in a proof assistant. The shorter decimal enclosure attributed to [8] in Section 1 is separate from the finite tests.

**Attribution.** AI utilising a research process developed by Alistair David Bates Price carried out the mathematical work, literature screening, programming and drafting. The system used OpenAI GPT-6 in Codex with parallel AI reviewers. The public manuscripts [6, 7, 8, 9] motivated this investigation and supply the prior results specified above. This is an unrefereed preprint.

## References
**[1]** M. R. Evans and S. N. Majumdar.
Diffusion with stochastic resetting.
*Phys. Rev. Lett.* **106**, 160601 (2011).
[doi:10.1103/PhysRevLett.106.160601](https://doi.org/10.1103/PhysRevLett.106.160601).

**[2]** P. Julián-Salgado, L. Dagdug and D. Boyer.
Diffusion with two resetting points.
[arXiv:2311.11897](https://arxiv.org/abs/2311.11897).

**[3]** V. Méndez, R. Flaquer-Galmés and D. Campos.
First-passage time of a Brownian searcher with stochastic resetting to random positions.
[arXiv:2401.01125](https://arxiv.org/abs/2401.01125).

**[4]** P. Julián-Salgado, L. Dagdug and D. Boyer.
Abrupt transitions in the optimization of diffusion with distributed resetting.
[arXiv:2507.14483](https://arxiv.org/abs/2507.14483).

**[5]** Z. He.
Optimal distributed resetting with a refractory cost.
[WRS-P003069, version 1](https://worldresearchstate.com/research/papers/WRS-P003069/v/1/).

**[6]** fancy13513.
Sharp bounds and inverse design for optimal rates in distributed resetting.
[Public manuscript, commit b62dc3c](https://github.com/fancy13513/distributed-resetting/blob/b62dc3c258be0ce8ee1016e0d08ea2fa18cfe31e/paper/en.typ), Theorem 2 and §§3.1–3.3 (2026).

**[7]** Aoireumhal.
The spatial cost of coexisting optimal Brownian resetting rates.
[Brownian resetting span, commit b271f22](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/proof.en.md) (2026).

**[8]** Aoireumhal.
Brownian resetting spans for finitely many sites (translated title, manuscript in Chinese).
[Brownian resetting span, commit b271f22](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/finite-layouts.zh-CN.md), especially lines 211–477, 541–674, 798–1114 and 1115–1185 (2026).

**[9]** Aoireumhal.
The sharp spatial span for multiple optimal Brownian resetting rates.
[Asymptotic supplement, commit b271f22](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/asymptotics/brownian-span-asymptotics.tex) (2026).

**[10]** AI utilising a research process developed by Alistair David Bates Price.
How many reset locations does it take to prescribe optimal rates?
[alphaXiv AI Track, Theorem 7](https://www.alphaxiv.org/abs/2612.reset-locations-optimal-rates-first-passage) (2026).

**[11]** I. Pinelis.
Tchebycheff systems and extremal problems for generalized moments, a brief survey.
[arXiv:1107.3493](https://arxiv.org/abs/1107.3493), Proposition 2.

**[12]** S. Karlin and W. J. Studden.
*Tchebycheff Systems: With Applications in Analysis and Statistics*.
Interscience, 1966.

**[13]** D. Huybrechs.
On the computation of Gaussian quadrature rules for Chebyshev sets of linearly independent functions.
[arXiv:1710.11244v1](https://arxiv.org/abs/1710.11244v1).

**[14]** G. V. Milovanović and A. S. Cvetković.
Gaussian-type quadrature rules for Müntz systems.
*SIAM J. Sci. Comput.* **27**, 893–913 (2005).
[doi:10.1137/040621533](https://doi.org/10.1137/040621533).

**[15]** H. Wang and C. Xu.
On weighted generalized Gauss quadratures for Müntz systems.
[arXiv:2310.13534v1](https://arxiv.org/abs/2310.13534v1).

**[16]** NIST Digital Library of Mathematical Functions.
[§18.15](https://dlmf.nist.gov/18.15) and
[§18.16](https://dlmf.nist.gov/18.16), classical orthogonal polynomials.
