# Mathematical review of the infinite-rate prescription

AI utilising a research process developed by Alistair David Bates Price.

Reviewed `infinite.tex`, SHA-256 `e36894a2600b54a60ea0d0b8a3af5c10f31604adfcf0f5aa4a585325ddc11618`, with the local supporting notes `../interval/infinite-audit.md` and `../extensions/domain-attack.md`. I participated in drafting the manuscript. This is a fresh calculation and adversarial self-review. No outside referee, bibliographic priority check or formal proof is represented here.

## Findings that affect the wording

I found no counterexample to either main theorem, the folded-interval construction or the endpoint derivative theorem as statements about probability laws. The infinite product, wave support and sign arguments work with arbitrarily clustered distinct rates and unbounded finite prescribed multiplicities satisfying the weighted sum. The common-level argument works on rough bounded connected open sets.

1. **Specify positive sample rates in the sampling corollary, lines 393–397.** The ambient rate set includes zero. If the list contains zero the displayed sum is undefined, and treating that term as infinity makes the corollary false. Take the list consisting of zero and the positive fourth powers. The two laws in the proof agree at the fourth powers and automatically at zero since both transforms there are one. They give distinct exit laws. Say “at distinct positive rates tending to infinity” or sum only over positive rates. Also change “different transforms elsewhere” at line 404 to “different transform values at every other positive rate.”
2. **Separate localization and variable level explicitly in the abstract, lines 30–34.** They cannot hold simultaneously for a fixed reference density and an infinite list with shifted level. Indeed, for any compactly supported signed perturbation of finite total variation a distance at least $a>0$ from the complement, starting from its support entails a displacement of at least $a$ before exit. Some coordinate must reach $\pm a/\sqrt d$ relative to its start. Bounding the discounted earliest such hit by a sum of discounted one-sided hits gives
   $$
   |F_{p+h}(s)-F_p(s)|\le 2d\|h\|_1 e^{-a\sqrt{s/d}} .
   $$
   Along unbounded minimizing rates of height $m$, this difference must equal $(m_0-m)s/[(1+ms)(1+m_0s)]$, impossible unless $m=m_0$. Lines 86–101 of the theorem already distinguish these cases. Suggested abstract phrase “At the reciprocal principal eigenvalue this density can agree with the normalized ground state off any preassigned interior ball. Allowing changes near the boundary, we also vary the minimum over an open interval.” This observation would also make a useful short remark after the theorem.
3. **Minor conventions.** At lines 100–101 the clause about no boundary regularity should explicitly refer to the base existence and characterization assertions, since the shifted-level log-concavity improvement uses smooth boundary. At lines 538–540 the endpoint conclusion is equality as densities almost everywhere, or pointwise on $(0,L)$ with the canonical extension to zero. The hypotheses permit changing the value of a representative at zero. At line 223 one may mention removing any zero at the disk center before applying Jensen. None of these conventions affects the main result.

## Necessity and sampling

The unit-time free displacement argument is uniform over starting points in any bounded open set and iterates by the Markov property. This gives a common strip of exponential integrability through zero. The clock formula uses a fresh start at each attempt and gives $M=g/F$, including $s=0$ by continuity. Every starting point is interior so $T>0$ almost surely. The transform $F$ is positive at all real finite nonnegative rates. Real analyticity of $M$ therefore excludes every bounded accumulation of equal-level contacts unless the graph is constant. This step rules out sequences approaching zero that a half-plane argument alone might miss. Discreteness on every compact interval gives countability.

The split at lines 185–211 remains valid for singular measures. For each fixed $\delta>0$, the surviving measure is dominated by a free Gaussian convolution of the initial probability, hence its density has $L^2$ norm at most $C_d\delta^{-d/4}$. The Markov property places this density against the $L^2$ resolvent applied to the constant function. This avoids evaluating a possibly exceptional representative of an $L^2$ semigroup against a singular law. The first term of the split is entire in $z$, the second is holomorphic on $\Re z>0$ by the spectral theorem, and continuation makes the resulting function independent of the fixed split.

Writing $x=\Re z>1$ and $R=1+|z|$, choosing $\delta=R^{-2}$ after continuation gives
$$
 |g(z^2)|\le eR^{-2}+C_d e |\Omega|^{1/2} R^{d/2}/(x|z|).
$$
Indeed one of $|z\pm i\sqrt\lambda|$ is at least $|z|$ and both are at least $x$. Thus $F(z^2)=O(R^{d/2+1})$ and $H_m(z^2)=O_m(R^{d/2+3})$. Division by $(1+z)^N$ for integer $N\ge d/2+3$ suffices. The physical transform need not be entire. Already $F_p(z^2)$ has poles on the imaginary axis. A direct complex expectation would not justify this estimate.

The disk map $1-2/z$ is bijective from $x>1$ to the disk. For $z>2$ the exact Blaschke weight is $2/z$. Each minimum of order $2a_j$ contributes $4a_j/\sqrt{s_j}$ for $s_j>4$. The other rates are finite in number in the nonconstant case. The factor $sF(s)$ and change of variable preserve orders there. In the constant case the exponential law follows by Laplace uniqueness. The first spectral coefficient of survival after time one is positive because surviving mass is positive and the ground state is strictly positive. In particular any initial point has positive probability of staying in a small interior ball for one time unit. This fixes the mean at $1/\lambda_1$. It does not generally identify the launch law. The same growth estimate holds for differences, proving the positive-rate sampling assertion.

## Entire symbol and support

The multiplicity-expanded list satisfies $\sum_i q_i^{-1}<\infty$. This forces only finitely many $q_i$ below any fixed threshold and implies $\sum_i q_i^{-2}<\infty$. The paired factors converge normally on compact sets since both deviations are $O_R(q_i^{-2})$ there. At any point where the finite factors are nonzero the product is nonzero by the convergent logarithm of the tail. At a prescribed imaginary-axis point, removing the finitely many vanishing factors gives a nonzero remainder, so each repetition contributes exactly two orders in $s$. At real $\sqrt{\lambda_1}$ none of the tail sinc factors vanishes by the cutoff choice. The bump has positive cosine integral there. On $z=i\sqrt{s}$ its transform is positive, the sinc terms become positive hyperbolic factors, and $(-1)^{k+1}i^{2k}=-1$. Evenness makes the remaining factor an entire function of $s$. No branch choice survives.

Local uniform convergence alone would not imply the claimed small support. The additional argument in lines 282–305 supplies it. For $0\le x\le\sqrt2$ the paired factor is bounded by $\exp((2-24\cdot3/20)x^2)\le1$. Above that threshold $(9/4)x^{-20}<1$. The same estimates apply at negative arguments. A common truncation index for the products gives the real-axis majorant of line 298 times any fixed polynomial weight in $L^1$, since the initial list is finite and the bump transform is rapidly decreasing. Each inverse transform consists of derivatives of the bump convolved with finite probability boxes of respective half-widths $1/q_i$, repeated 24 times in the tail. Thus every support is contained in $[-r,r]$ with
$$
 r=\sup_{t\in\operatorname{supp}\eta}|t|+24\sum_{i\ge N}q_i^{-1}<\rho .
$$
Fourier inversion gives uniform convergence of every derivative. Common support gives $L^1$ convergence, identifying the Fourier transform even at complex arguments by uniform control on compact sets. In particular integration by parts yields, for each integer $j\ge0$,
$$
 |D(z)|\le C_j(1+|z|)^{-j} e^{r|\Im z|}.
$$
This proves the desired exponential type without assuming that the infinite polynomial product has uniform polynomial growth off the real axis. It also gives $|W(s)|\le C'_j(1+|s|)^{-j}e^{r\sqrt{|s|}}$ after increasing the derivative count and bounding near zero separately. The compact perturbation gap may therefore become exponentially small at large rates. Exact prescribed zeros still follow from the sign, with no claim of a uniform gap.

## Wave transfer, signs and positivity

The support of the free wave at time $t$ lies inside the closed $|t|$-neighborhood of the support of $b$. The cone energy argument bounds the flux by $(|v_t|^2+|\nabla v|^2)/2$. Zero energy gives vanishing derivatives in the cone, and initial zero displacement fixes the otherwise constant solution. Time reversal handles negative times. The support margin puts all relevant cones of propagation from the data strictly inside the chosen ball. There is no assumption of a regular boundary of the physical domain.

For pairings only, $U_s=1-sR_s1$ almost everywhere suffices. Distributionally $\Delta U_s=sU_s$ in the interior, including $s=0$. The wave is smooth with uniformly compact spatial support for $|t|\le\rho$, allowing time differentiation under the integral and integration by parts without traces. Hence the two scalar multipliers are $D(i\sqrt s)$ for $U_s$ and $D(\sqrt{\lambda_1})$ for $p$. These prove zero mass, the prescribed sign and a nonzero first projection. Replacing $h$ by $h+2\Delta h/\lambda_1$ multiplies the former by $1+2s/\lambda_1$ and the latter by $-1$.

For the fixed level one may take $0<\varepsilon<\min_{\operatorname{supp}h}p/(2\|h\|_\infty)$. The exact gap is
$$
 M_f-m_0=\varepsilon(1+m_0s)s^{k-1}W(s)\,\frac{\int b U_s}{F_f(s)}.
$$
Every factor except the prescribed zeros is strictly positive at finite positive rates. At zero the displayed quotient tends to $\int b>0$, losing exactly one order from $s^k$. Taking $k=1$ excludes zero and $k=1+\ell$ gives order $\ell$. Empty positive lists cause no issue when zero alone is prescribed.

## Shifted levels and rough boundaries

For $f\in D(A)$ of integral one, $AR_s1=1-sR_s1$ gives the stated resolvent identity. By the spectral gap, $I-mA$ is invertible near $m_0$ except at $m_0$ itself, with the inverse bounded on $p^\perp$ uniformly there. The coefficient $(1-m\lambda_1)/\beta$ is positive after the sign choice. Its projection onto the first mode is exactly normalized as $p$ in $f_m^*$. The remainder is small in $L^2$, and successive local elliptic estimates give all compact interior derivatives. The two fixed versions of the source suffice on the two sides of $m_0$.

A potential pitfall is that this convergence alone gives no global positivity. Lines 442–461 handle it correctly. For $v=(f_m^*)_-$ the weak equation gives $-\|v\|_2^2+m\|\nabla v\|_2^2=0$ since the source support lies in the region of strict positivity. The restricted Rayleigh infimum is attained by compact embedding and exceeds $\lambda_1$ by simplicity. Thus $v=0$ for $1/m<\Lambda$. Every component exterior to the closed ball reaches a neighborhood of that ball by a path in the connected open domain, stopping at first contact. Interior superharmonicity then yields strict positivity. Normalization divides by a scalar tending to one. Pairing the normalized forcing against $R_s1$ gives $c_m s^{k-1}W(s)\int bU_s$ with $c_m>0$ as required. The allowed interval of levels may depend on the data. There is no asserted uniform width or continuity of the chosen density at the central level.

## Concavity, folding and endpoint regularity

With the quoted Andrews–Clutterbuck gradient modulus for smooth strictly convex sets, the difference quotient gives the claimed $-\pi^2/D_\Omega^2$ Hessian bound. The convex gauge approximation works because a bounded convex open neighborhood of zero contains a ball and has a globally Lipschitz gauge. Mollification, adding a small strictly convex quadratic and taking levels below one with enough margin yields smooth strongly convex inner approximants exhausting compact subsets. Domain monotonicity and interior test functions give convergence of eigenvalues. Zero extension, compact embedding, simplicity and interior estimates give the necessary local convergence of the eigenfunctions. No smoothness of the limiting convex boundary is used here. Compact perturbations preserve the strict Hessian bound with a smaller constant. For shifted levels the additional smooth-boundary hypothesis allows global elliptic bootstrapping and a smooth normal collar. Division by the boundary distance costs one derivative and Hopf gives a uniform positive lower bound on the quotient for $p$. Thus the log ratio tends to zero in $C^2$. Neither argument supplies smooth zero extensions of the densities beyond arbitrary open domains.

The folded interval has the asserted normalized cosine since the integral of the full cosine is $2/\sqrt{\lambda_1}$. The vanishing derivative at zero is compatible with strict decrease on $[0,L)$. Negative second derivative on the support region and the homogeneous equation elsewhere suffice. The boundary expansion uses an exponentially small reflected contribution bounded by $e^{-La}\|f\|_1$. Every Taylor term contributes its endpoint derivative divided by the corresponding power of $a$, with the factorial canceled. The model sine transform is $\lambda^2/(a^2+\lambda^2)$, so agreement along an unbounded subsequence fixes all Taylor coefficients. Analyticity on the entire interior and across the absorbing endpoint is essential to this continuation argument. The constructed smooth densities can themselves be analytic near the absorbing endpoint. Nonnegativity and normalization force $\lambda L=\pi/2$ after continuation. A constant mean determines the folded law by density of polynomials in $y^2$.

Finally, in the empty-set example the supporting plane is hit no earlier than exit. The geometric tail has mass $2^{1-j_0}$ before the mixture weight and $2^{-j_0}\ge1/(2\sqrt s)$ for $s\ge4$. This gives the stated vanishing upper bound for the mean. Local finiteness is sufficient for interior smoothness. Folding the construction on $(-L,L)$ also works for the reflected interval.

## Scope of this assessment

The local interval note uses a bilateral transform and the opposite sign for the perturbation, consistent with the Fourier convention in this draft. Its smaller damping exponent is unnecessary here. The local domain note also sketches non-self-adjoint elliptic generalizations. Those are outside the manuscript and this verdict. The cited heat-semigroup identification, elliptic regularity and the Andrews–Clutterbuck comparison are used as standard inputs. I checked the calculations from these inputs and did not retrieve external sources or establish priority.
