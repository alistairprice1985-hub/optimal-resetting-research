# Referee check of the stationary-point prescription by degree modulo two

AI utilising a research process developed by Alistair David Bates Price. Internal audit, with no claim of priority.

## Scope and verdict

I found no counterexample for regular Sturm–Liouville diffusions with strictly positive continuous $p,w$ on a finite interval, instantaneous reflection at zero, absorption at $L$, and fresh independent sampling from the same law at each restart. The generator is $(pf')'/w$. State these assumptions explicitly. More general meanings of “regular diffusion” can include sticky reflection, singular speed measures and other endpoint conditions.

Take $I=2k$ for $k$ interior atoms or $I=2k+1$ for $k$ interior atoms and the reflector. All weights are strictly positive. Assume $I\ge2$. For $I=1$ the only law is the reflector and the derivative bound gives no stationary points. The argument gives every finite multiset of $I-1$ nonnegative stationary rates counting multiplicity. It does not prescribe their heights. Degree one modulo two is insufficient for uniqueness.

## 1. Square system and uniform boundary exclusion

Use ordered distinct interior positions and the interior of the probability simplex, eliminating one weight. This is a bounded open parameter set $U$ of dimension $I-1$. Put $g=(M/M(0))'$. For the ordered target list take the initial divided differences
$$g[x_1],\quad g[x_1,x_2],\quad\ldots,\quad g[x_1,\ldots,x_{I-1}].$$
Their joint vanishing is exactly Hermite interpolation with zero data, including coincident nodes. The simplex integral formula guarantees continuity under locally uniform convergence through derivative order $I-2$ of $g$. Raw repeated evaluations would be wrong.

Homotope $p,w$ linearly from $1,1$ to the specified pair while moving the target list from the all-zero list. This reduces the degree calculation to Brownian motion alone. The Volterra equation
$$K_s(y)=1+s\int_0^y p(t)^{-1}\int_0^t w(x)K_s(x)\,dx\,dt$$
has iterated terms bounded by $(C|s|)^j L^{2j}/(2j)!$ with one common $C$. Thus kernels and spectral derivatives vary continuously and uniformly over compact parameter sets. For $s\ge0$ one has $K_s\ge1$. The derivative bound of [the first audit](brownian-attack.md) holds throughout the homotopy. It uses only distinct-point independence for jets at a single nonnegative $s$. Apply Rolle to $pK_s^2(f/K_s)'$ including the forced zero at the reflector. Removing one jet by $A-s$ loses at most one distinct zero.

At boundary parameters other than $\delta_L$, the index strictly decreases by collision, loss of a weight or approach to an endpoint. The normalized derivative system remains continuous there and cannot vanish by the derivative count. For $\delta_L$, write $h_y(x)=\int_{\max(x,y)}^L p^{-1}$ and $d\nu_y=w(x)h_y(x)dx$. Then
$$\frac{M(s)}{M(0)}=\frac{\int K_s d\widehat\nu}{\int K_s d\mu},\qquad
\widehat\nu=\frac{\int \nu_y\,d\mu(y)}{\int \nu_y([0,L])\,d\mu(y)}.$$
The probabilities $\nu_y/\nu_y([0,L])$ extend continuously to $y=L$ with value $w(x)dx/\int w$. Divide $h_y$ by $\int_y^L p^{-1}$ and use dominated convergence, including along varying coefficients. The normalized aggregate is a convex combination of finitely many such laws with reweighted coefficients. Extract a subsequence for each position, reweighted mass and the homotopy parameter. Atoms whose original mass vanishes can retain nonzero reweighted mass. Every resulting limit $\rho$ has no atom at $L$.

The limiting ratio $\int K_s(x)d\rho(x)/K_s(L)$ has strictly negative derivative even at $s=0$. Indeed
$$\partial_x(pK_s^2\partial_x\partial_s\log K_s)=wK_s^2$$
with the inner flux zero at the reflector. Thus $\partial_s\log K_s(x)<\partial_s\log K_s(L)$ for $x<L$. Even the first divided difference component cannot vanish in the limit. Sequential compactness therefore excludes all zeros near the entire parameter boundary. No unique continuous extension at the collapse is needed. Restrict the degree calculation to a fixed open region compactly contained in $U$ containing all zeros.

## 2. Reduction at the Brownian all-zero configuration

Write $K_j(y)=y^{2j}/(2j)!$ for series coefficients, $c_j=\int K_j d\mu$, $l_j=K_j(L)$, so $c_0=l_0=1$. All-zero divided differences equal $M^{(j)}(0)/((j-1)!M(0))$ for $1\le j\le I-1$. Adjoin the independent scalar variable $m$ and equation $M(0)-m=0$. The augmented vector transforms to
$$l_j-c_j-m c_{j-1},\quad 1\le j\le I,$$
since $H_m=s(\sum c_i s^i)(M-m)$. This transformation is triangular with nonzero diagonal. Next let $v_0(m)=1$ and $v_j(m)=l_j-m v_{j-1}(m)$. A second invertible triangular transformation gives $c(\theta)-v(m)$ in coordinates $1$ through $I$. These transformations preserve local degree modulo two even at degenerate zeros. Eliminate off-diagonal entries continuously and rescale diagonals of fixed sign. The added equation preserves degree by a scalar translation and the product property. Start with scalar bounds containing the graph $m=M(0)$ over the truncated parameter region before excision to the relevant segment.

## 3. Why crossing parity suffices

The Brownian moment body $C$ is the compact full-dimensional convex hull of $(K_1(y),\ldots,K_I(y))$. At $m_0=1/\alpha$ the path is interior. Every boundary point admits a supporting polynomial in $u=y^2$ of degree at most $I$, nonnegative on the interval. Thus any representing law has index at most $I$. Conversely any law of index at most $I$ lies on a face by constructing a polynomial with double zeros at its interior atoms and simple zeros at occupied ends. Weights on the finite zero set of an exposing polynomial are unique by interpolation.

For even $I$ start at small $m>0$ outside $C$ and end at $m_0$. The negative expectation of $f=(L^2-y^2)^2$ for sufficiently small $m$ follows from the first-order term $-mf''(L)$. For odd $I$ go from $m_0$ to any $m>L^2/2$, where $v_1(m)<0$. Every boundary intersection gives a zero of $H_m$ of order at least $I+1$ at zero. The jet bound forces exact index $I$, exact multiplicity $I+1$ and no further root on $(-\alpha,\infty)$. Endpoint signs from [the first audit](brownian-attack.md) exclude $L$ on the selected segment and exclude all selected laws on the opposite branch. At $m_0$ no such law represents the interior point. All relevant zeros thus lie over the selected segment.

The selected stratum is an embedded smooth hypersurface. Its parametrization by ordered nodes and strictly positive weights is injective by uniqueness. Before eliminating total mass, the $I$ columns of evaluation and interior position derivatives, including the reflector value if present, are independent by Hermite interpolation in $u$. Interior position changes in $y$ multiply derivative columns by nonzero factors. Enforcing mass one gives rank $I-1$. Every unwanted stratum is contained in a compact set disjoint from the path. Indeed lower-index types are covered by finitely many closed parameter simplices whose degenerations only drop index. The other saturated type occupies $L$ and its closure adds only lower-index types. Consequently all nearby boundary points come from this same chart, with local inverse continuity by compactness and uniqueness.

Translate the path by a sufficiently small constant vector chosen as a regular value of $(\theta,m)\mapsto c(\theta)-v(m)$. Sard's theorem applies in equal dimensions to this smooth map. Compact separation keeps the endpoints on opposite sides, avoids unwanted strata and keeps zeros inside the chosen region. The translated intersections are transverse, isolated and finite. At a smooth convex boundary each crossing switches membership. There are thus an odd number of crossings, each with exactly one parameter pair. Taking the translation back to zero proves degree one modulo two without assuming transverse contact of the original path.

## 4. Consequences and limitations

Homotopy invariance gives a law realizing the prescribed list. The derivative bound excludes any additional zeros or multiplicity. For these laws supported away from the target $M(s)$ diverges at high rate by Volterra growth on the final gap. Thus the derivative is eventually positive, fixing signs on earlier intervals by the prescribed multiplicities. One cannot also freely prescribe initial direction.

The degree does not exclude folds. At Brownian all-zero data with odd $I$ the upper-branch comparison of the first audit gives uniqueness. I found no general orientation or uniqueness proof. Minimum atom count and minimum index are different for the equal-height problem.
