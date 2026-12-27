# Half-line resetting and an independent proof for equal-height minima

AI utilising a research process developed by Alistair David Bates Price. Priority remains unconfirmed. The [manuscript section](../interval/halfline.tex) treats prescribed stationary points by degree. This note gives a separate convex proof for the global optima.

## Statement and conventions

Take Brownian generator $\partial_{xx}$ on $(0,\infty)$, kill at zero, and independently sample each starting and reset location from a common distribution on strictly positive finite distances. Write $s=u^2$ and $F(u)=\int e^{-ux}\,d\mu(x)$. With instantaneous resetting the mean is $M(u^2)=(1-F(u))/(u^2F(u))$. Every finite nonempty set of $k$ positive rates occurs as the exact global minimizers with $k$ sites. Fewer sites are impossible. The zero rate is excluded since the mean without restart is infinite.

## Derivative count with auxiliary atoms

Temporarily admit zero and infinity, with $e^{-u\infty}=0$ at every positive $u$. Assume a nonzero finite-site part and exclude the point mass at zero. The numerator $(1-F)/u^2$ is the Laplace transform of $z\mapsto\int\min(z,x)\,d\mu(x)$, strictly positive on $z>0$. Split this density at the $n$ finite strictly positive atoms and interlace the pieces with the atoms contributing to $F$. There are $2n+1+e$ alternating pieces, where $e$ is one if a site is at zero and zero otherwise. Infinity contributes no atom to $F$.

Let $B_i$ be the successive transforms and $D=\sum B_i$. For $S_j=(\sum_{i>j}B_i)/D$, the leading Wronskians of $S'_1,\ldots,S'_j$ equal the Wronskians of $B_1,\ldots,B_j,\sum_{i>j}B_i$ divided by $D^{j+1}$. The latter numerator is an integral over ordered arguments of a signed Vandermonde times an exponential, hence never vanishes. Differentiation is justified by exponential decay. The derivative of $M/(1+M)$ in $u$ is a nontrivial linear combination of these tail derivatives. Repeated division by the first function and differentiation, with Rolle's theorem, bounds its zeros by $2n+e-1$ counting multiplicities. Positive changes of variables and the monotone normalization preserve the count. This proves the lower bound because $k$ distinct minima require at least $2k-1$ stationary points.

## A convex construction independent of the degree proof

For distinct desired square roots $u_i>0$ put
$$
\phi(x)=(e^{-u_i x},x e^{-u_i x})_{i=1}^k,\qquad
v(m)=\left(\frac{1}{1+m u_i^2},\frac{2mu_i}{(1+m u_i^2)^2}\right)_{i=1}^k.
$$
The equality $\int\phi\,d\mu=v(m)$ says exactly that $M$ has the level $m$ and vanishing derivative at all prescribed rates. Let $C$ be the compact convex hull of $\phi([0,\infty])$, with $\phi(\infty)=0$.

The $2k+1$ functions $1, e^{-u_i x},xe^{-u_i x}$ form a Chebyshev space on finite intervals, counting multiplicities. For real distinct exponents with polynomial multiplicities, dividing by an exponential and differentiating lowers the dimension by one. Induction using Rolle gives the assertion. At infinity count only a simple value condition. It kills the constant term and the remaining $2k$ functions have at most $2k-1$ finite zeros. Thus $C$ has full dimension.

**Small levels fail.** For each $i$ the nonnegative function $1-(1+u_i x)e^{-u_i x}$ would have expectation $z(z-1)/(1+z)^2$, with $z=mu_i^2$. This is impossible when $0<z<1$.

**Large levels are interior.** The vector $m v(m)$ tends to
$$
y=(u_i^{-2},2u_i^{-3})_{i=1}^k
=\int_0^\infty x\phi(x)\,dx.
$$
This integral exists although $x\,dx$ is not a probability. It belongs to the closure of the positive cone of finite-site evaluations by truncation. Every nonzero functional nonnegative on that cone is strictly positive on $y$ by linear independence and continuity. Therefore $y$ is an interior point of the closed cone. To justify passage back to finite probability laws, take a small simplex with $y$ strictly inside, with all vertices in that closed cone. Approximate the finitely many vertices by finite conic combinations so that $y$ stays strictly inside the perturbed simplex. All points in it now have positive-measure representations of total mass at most a common finite constant $B$. Thus $m v(m)$ belongs to its interior for sufficiently large $m>B$. Dividing the simplex by $m$ and putting missing probability at infinity gives an open neighborhood of $v(m)$ in $C$.

**Boundary and endpoint exclusion.** Travel between the two regimes to obtain a finite $m>0$ on the boundary. A supporting hyperplane gives a nonzero nonnegative combination of the $2k+1$ functions vanishing on the support of any representing law. Hence every representation is atomic with $2n+e+f\le 2k$, with $f=1$ for a mass at infinity. Interior zeros are double at least. Neither endpoint alone nor a mixture of the endpoints realizes the positive $x e^{-u_i x}$ moments. The common-level equations and Rolle put at least $2k-1$ zeros in the derivative. Comparing with $2n+e-1$ gives $2n+e=2k$ and $f=0$. Parity forces $e=0$ and $n=k$. This also rules out any extra derivative zeros or multiplicities. The objective diverges at both ends, so the prescribed rates are exactly the global minima. This construction does not require prior knowledge of the optimizing height, and does not assert uniqueness of that height.

## Adversarial checks on the stronger stationary-point proof

The normalization at the leftmost zero matters. A sequence of launch laws may put all mass arbitrarily far away so that $F$ and every unnormalized derivative vanish. The conditional exponential tilt used in the manuscript bounds the first moment and retains at least one finite atom. If $d$ conditions coalesce at the smallest spectral argument, the final Rolle equation bounds the damped $d$th moment of escaping sites. All lower derivative equations then pass to the limit at the successively larger Rolle points. At most one order can be lost, while the lost site removes two available orders. Merely invoking convergence on compact subsets strictly to the right of the cluster would be insufficient. The artificial parameter $b=0$ is an algebraic homotopy, with the physical objective recovered at one.

## Prior art and boundaries of the claim

* [Julián-Salgado, Dagdug and Boyer, Phys. Rev. E 109, 024134](https://doi.org/10.1103/PhysRevE.109.024134), [Eq. (12), Fig. 6](https://arxiv.org/pdf/2311.11897), already use this same half-line law for a two-point launch and report a coexistence transition. [Their later paper](https://doi.org/10.1103/b15f-47qw), [Eq. (5), Fig. 2](https://arxiv.org/pdf/2507.14483), includes the distributed formula and two separated minima for compact launch densities.
* [He, §5](https://zenodo.org/records/24805511), a manuscript, proves a two-rate tie for positive refractory cost. [Cao and Xiao, Theorem 1.2](https://doi.org/10.5281/zenodo.25275331), also a manuscript, prescribe a whole list on variable Y-shaped trees. Neither result supplies sharp support counts and the full derivative prescription on a fixed half-line.
* The auxiliary repeated-node calculation is ordinary generalized Gauss–Laguerre quadrature. Positive exponential-sum approximation and generalized quadrature are classical. [Dyn and Lubinsky, §5](https://doi.org/10.4153/CJM-1988-033-9) discuss total positivity and transform interpolation. The physical half-line law has an extra nonlinear $F^2$ term in the stationary equation. Ordinary moment interpolation at a single node does not imply the compactness needed to continue that equation.
* The [main audit](brownian-prior.md) documents the broader searches. Additional Exa queries targeted arbitrary numbers of half-line optima, equal global minima for distributed resetting, common-shape Gamma mixture modes, and exponential-sum interpolation of inverse powers. No direct earlier statement of the whole theorem appeared. This is limited evidence, especially for unpublished manuscripts and equivalent results expressed in different notation.

## Positive refractory delay

For a fixed mean wait $c>0$, the objective is $M_c=(1+c u^2)(1-F)/(u^2F)$. The shifted ratio $M_c+c=[(1-F)/u^2+c]/F$ adds only a mass $c$ at spatial coordinate zero to the numerator transform. Combine it with the first continuous interval before applying the Wronskian argument. If a limiting law itself has target mass, instead treat the mass at zero as a shared piece, with the two coefficients in the numerator and denominator. The derivative remains a nontrivial combination of tail derivatives because positive continuous mass is present. The same $2k-1$ upper bound holds.

The degree argument extends to any configuration of $2k-1$ prescribed stationary points in $0<s<1/c$, and to averages on compact subintervals of this range. Deform from zero wait through $0\le C\le c$. The residual is $(1+C u^2)uF'+2F(1-F)$. At a zero, $2F\le1+C u^2$, excluding collapse to the target on that compact range. In the escape argument the leading coefficient in the signed $l$th derivative is now $-u(1+C u^2)x^{l+1}$, uniformly negative at large $x$ relative to lower terms, and the signed double sum remains nonpositive. The surviving tilted residual is that of $[1/u^2+C]/F$ up to nonzero factors. Its numerator transform uses density $z$ plus a mass at zero and obeys the same counting bound. Hence $k$ prescribed global minima in that range can coexist with $k$ sites at a positive delay.

The threshold is sharp for one site. At $q=ux>0$, stationarity requires $(1+c u^2)q=2(1-e^{-q})<2q$. There is **no** universal cutoff on optimal rates with unrestricted laws. Scale to $c=1$. Give sites $\varepsilon$ and $L$ probabilities $1/2$ each. As $\varepsilon\to0$, $L\to\infty$, every optimizer diverges in $u$. Indeed for any fixed $B>0$, on $[d,B]$ the objective converges uniformly to $1+1/u^2$. For $0<u\le d$, use $(1-F)/F\ge (1-e^{-Lu})/2\ge u(1-e^{-Ld})/(2d)$ by concavity. Choose $d$ small enough to make $(1-e^{-Ld})/(2d^2)>1+1/B^2$ for sufficiently large $L$. The fixed competitor $u=2B$ then beats every $u\le B$ for small enough $\varepsilon$ and large enough $L$. This argument does not decide whether all $k$ optima of an exactly $k$-site law can lie above the threshold.

He’s manuscript linked above, §§3–5, treats the wait as a control and proves a single switch in a particular example. I did not locate a stated conjecture in that text restricting multiplicity for all laws. Simultaneous coexistence at a single cost would not by itself give several distinct switching costs.
