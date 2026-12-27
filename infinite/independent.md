# Independent mathematical review of the two inverse-resetting drafts

Internal AI review of superseded drafts, now combined in [domains.pdf](domains.pdf). No external peer review is implied.

I checked the following local sources.

- `critical.tex` at SHA-256 `d9552a51a162588d3f72ffdd5436dc449a2a542a385c3d4ad71d3992529e20f9`
- `infinite.tex` at SHA-256 `31b483c268092b24474ec9c9f72bcaa131d2f029ba63427170fb18f014892ab1`

**Verdict.** I found no fatal flaw in the two characterizations or the density assertions. In particular the proof for the *entire critical multiset* survives arbitrary clustering at large rates, repeated targets, small spectral overlaps, vanishing launch densities at the boundary, and a sequence of unrelated finite-dimensional fixed points. The upper and lower bounds on the multiplier of the prescribed product are crucial. They rule out both extra roots and increases of order in the limit. I give some recommended clarifications and a strengthening specific to the constructed critical laws below.

This is an internal mathematical review, independent of drafting. It uses the standard spectral, elliptic, complex-analytic and convex-domain inequalities invoked in the drafts. No external literature, theorem-number or priority verification is represented here.

## I. Stationary rates in `critical.tex`

### 1. Analytic necessity

There is no justification for a direct complex expectation on all of \(\Re z>0\) at rate \(z^2\). Splitting the survival integral at **fixed** \(\delta>0\) cures this. After the split, the surviving measure has a Gaussian-dominated density with \(L^2\) norm at most \(C\delta^{-d/4}\). Pairing this density with the resolvent requires no choice of a representative of an \(L^2\) function at a singular initial point. The pairing should be read as bilinear. Each split is holomorphic for \(\Re z>0\), and all agree on positive real \(z\). Only after this argument is it legitimate to put \(\delta=(1+|z|)^{-2}\) in estimates.

With \(R=1+|z|\), \(x=\Re z>1\), I get
\[
 |G(z)|\le eR^{-2}+C e |\Omega|^{1/2} R^{d/2}/(x|z|).
\]
The resolvent estimate follows by factoring \(z^2+\lambda\) into \(z\pm i\sqrt\lambda\). Thus \(G,J\) and, on \(x>2\), their first derivatives have polynomial upper bounds. The holomorphic numerator \(G'J-GJ'\) equals \(2z J^2M'(z^2)\) on the positive axis. This avoids dividing by possible complex zeros of \(J\). The nonconstant case makes the numerator nontrivial. The map \(1-4/z\) indeed maps \(\Re z>2\) onto the unit disk. Real \(z>4\) contributes exactly \(4/z\) to the Blaschke sum. Any zero at the disk center is harmless after extracting a finite power. The uniform exponential tail gives real analyticity at zero, ruling out a hidden accumulation of small rates. This argument works for arbitrary probability laws on bounded open sets.

### 2. Visible eigenfrequencies

The claim of a usable mode in **every sufficiently high fixed-width frequency window** is stronger than the usual statement that the Dirichlet operator has many eigenvalues. Counting eigenvalues alone would be insufficient. I checked the two test functions making it work.

For \(v=\chi(t)\cos jt\), the spectral identity follows by integrating against the zero-trace function \(v-1\), whose Laplacian equals that of \(v\). More explicitly,
\[
 \langle(-\Delta-j^2)v,\phi_i\rangle
   =(\kappa_i^2-j^2)\langle v,\phi_i\rangle
      -\kappa_i^2\langle 1,\phi_i\rangle.
\]
On the block \([j,j+1)\) the first coefficient is at most \(2j+1\), and \(\kappa_i^2\ge j^2\). The bound for \(j=0\) follows separately from finite volume. Thus \(\|P_j1\|_2=O((1+j)^{-1})\) without any assumption on eigenvalue spacing.

For \(u=J^{-1/2}\chi\sin(qt)\), the Jacobian factor cancels the order-\(q\) term from the normal first derivative since \(2\partial_t(J^{-1/2})+(\partial_t\log J)J^{-1/2}=0\). There are no mixed tangential-normal second derivatives in tubular normal coordinates. The remaining order-\(q\) term is supported in the interior where the cutoff changes. Consequently \(g\in D(A)\), \(\|(A-q^2)g\|_2=O(q^2)\), and only \(h\in L^2\) with bounded norm is needed. No higher Dirichlet compatibility condition on \(u\) or \(h\) is being assumed. The spectral divisor in a far block is at least \(c(j+q)|j-q|\) for \(|j-q|>D\ge3\). Inverting once on \(h\) and twice on \((A-q^2)g\) gives precisely the two terms of the manuscript.

For the pairing outside the window, I obtain the following absolute estimates after multiplying by \(\|P_j1\|_2\).

| Frequency block | Contribution after summing |
|---|---|
| \(j<q/2\) | \(O(\log(2+q)/q^2)\) |
| \(q/2\le j\le2q,\ |j-q|>D\) | \(O(1/(qD)+\log(2+q)/q^2)\) |
| \(j>2q\) | \(O(q^{-2})\) |

The middle estimate uses a square-summable inverse distance and a truncated harmonic sum. Its constants are independent of \(D\). The collar integral for \(\langle1,u\rangle\) has leading term \(|\partial\Omega|/q\), including both endpoints in dimension one. Choose \(D\) first and then \(q\) large. Cauchy–Schwarz gives a lower bound \(c/q\) for the visible projection of the constant function. Comparison with a containing cube counts **all** basis vectors there, including multiplicities, by \(Cq^d\). At least one real basis vector has absolute integral \(\ge c q^{-1-d/2}\). Dividing by this integral costs only a polynomial. Standard homogeneous Dirichlet elliptic estimates followed by Sobolev embedding give the claimed polynomial \(C^m\) bounds.

Choosing one such frequency per arithmetic window gives \(y_m=m/\alpha+O(1)\) and a uniform positive gap if the spacing exceeds twice the window half-width. The proof never requires a lower bound on gaps of the entire spectrum. An unselected mode can be arbitrarily near a selected one, or have the same eigenvalue.

### 3. Selection by a counting density

I tried to break the selection by putting very many nearly coincident targets in sparse remote clusters. The proof only uses their contribution to a positive cumulative sum. The nodes never occur in divided differences against one another.

After discarding finitely many targets from the *weight design only*, \(\alpha/2\le w(t)\le\alpha\). Since \(W\) is Lipschitz with constant \(\alpha\), the retained count up to \(t\) is exactly \(\lfloor W(N_y(t)/\alpha)\rfloor\), where \(N_y(t)\) is the original count. This is \(W(t)+O(1)\). It gives two-sided linear bounds on \(x_j\) and bounded gaps above. The original gaps supply uniform separation below. Thus
\[
 |\lambda_j-\lambda_l|\ge c|j-l|(j+l).
\]
This works for an arbitrary listing of the targets satisfying the sum criterion.

For \(K_x(t)=\log|1-x^2/t^2|\), the origin and \(t=x\) are integrable singularities. Remove fixed intervals of radius smaller than half the minimum gap, excluding the atom at \(x\). Their absolute integrals against \(w\) are \(O(\log(2+x))\). On either remaining interval the kernel is monotone, with total variation \(O(\log(2+x))\). The discrepancy after deleting one atom is bounded by the old discrepancy plus one. This proves the stated error by Stieltjes integration by parts. At infinity the kernel is \(O(x^2/t^2)\) for fixed \(x\), so there is no boundary contribution there.

The antiderivative check is \(J(v)-vJ'(v)=\log|1-v^2|\) with \(v=x/q\). Also \(qJ(x/q)\to0\) at both \(q\downarrow0\) and \(q\to\infty\). Thus the sign of the new integral is **positive**,
\[
 \int_0^\infty K_x(t)w(t)\,dt
 =2\sum_{\rm tail} J(x/q_i)
 \ge 2\sum_{\rm tail}\log(1+x^2/q_i^2).
\]
Interchange of sum and integral is justified by \(\|K_x\|_1\sum1/q_i<\infty\). The derivative comparison on each side of one, continuity at one and equality at zero give the last inequality. Removing the far denominator factors beyond \(n+1\ge j\) increases the log denominator, since each removed factor is in \((0,1)\). The log numerator of any prefix is bounded by one copy of the last sum plus the finite-head contribution \(O(\log(2+x))\). For any fixed integer \(H\), the first \(H\) terms of the tail sum have asymptotic growth \(2H\log x+O_H(1)\); this suffices for rapid decay even for arbitrarily sparse lists.

Choose \(\eta\) below one fourth of the minimum selected squared-frequency separation and less than half \(\lambda_1-a\). The perturbations keep all denominators away from zero and preserve the ordering. Varying numerator factors costs \(O(\eta\sum_i(1+t_i)^{-1})\). The remaining cost is bounded by
\[
 C\eta\sum_{l\ne j}(\lambda_l^{-1}+|\lambda_l-\lambda_j|^{-1})
 =O(\eta)
\]
uniformly, since \(|l-j|(l+j)\ge |l-j|^2\). These bounds apply on the **whole parameter box**, before choosing any solutions.

### 4. Rational interpolation and matching the poles

The assignment argument has the correct sign at \(z_j=-\mu_j\). Replacing column \(l\) by \(j\) in row \(i\) multiplies a product by \((t_i+\mu_l)/(t_i+\mu_j)\). Its original value minus the replacement divided by \(z_j-z_l=\mu_l-\mu_j\) is the original value times \(-1/(t_i+\mu_j)\). Summing gives the log derivative of \(P_n\). In the Laurent expansion the simple coefficient, after removing \(P_n(z_j)/D_N'(z_j)\), is
\[
 v_j P_n'(z_j)/P_n(z_j)+\sum_{l\ne j}(v_l-v_j)/(z_j-z_l)=0.
\]
The left side of the rational identity is \(O(s^{-2})\) at infinity, so the double poles determine the whole function. The factor \(\mu_j\) in \(d_j\) is essential and correct. The earlier Lean result `Cauchy.permanent_identity` in the junction project covers the combinatorial identity after reversing the signs of the nodes and root parameters. That does not constitute a formal verification of this analytic theorem.

As a separate arithmetic check I enumerated the permutations with exact rational arithmetic for \(0\le n\le6\), all \(0\le k\le n\), taking \(k\) zero entries followed by the appropriate prefix of \((1,1,1+10^{-16},10^{10},49,10^7)\) and \(\mu_j=(2j+1)^2+(-1)^{j-1}10^{-7}\), \(1\le j\le n+1\). The positive normalization and all nonzero double coefficients passed. The identity held in all 336 evaluations at \(s=0,\ldots,2n+3\). These checks test the formulas, leaving the general proof to the algebra above.

The bound \(0<v_j\le\mu_j\) follows immediately from the chosen normalization. Thus the extra powers in \(d_j,c_j,\lambda_jc_j\) are absorbed by rapid decay. In the fixed point map, the uniform bound
\[
 \lambda_j/|\mu_l-\lambda_j|\le1+C\mu_l\quad(l\ne j)
\]
uses only the minimum separation of the selected eigenvalues. In particular \(\sup_{n,j,\mu}a\lambda_j\sum_{l\ne j}|c_l|/|\mu_l-\lambda_j|\) and \(\sup_{n,j,\mu}a\lambda_j|c_j|\) are finite. Choose \(|\epsilon|\) making the first bound times \(|\epsilon|\) less than \(1/2\), and twice the second times \(|\epsilon|\) less than \(\eta\). This order of choices avoids circularity. There is no need for equicontinuity, uniqueness of solutions or a limiting fixed point in an infinite-dimensional box. Each finite map is continuous because all permanent terms are strictly positive with a nonzero normalizer.

At a fixed point the shifts are nonzero. Hence the expression
\[
 1+\epsilon a s\sum c_l/(s+\mu_l)
\]
really has a zero at each \(-\lambda_j\), away from any of its poles. After multiplication by \(D_N\) it is a polynomial of degree at most \(N\) with value one at zero. The \(N\) distinct zeros establish the exact factorization. No untracked complex roots remain. The partial fraction expansion is proper, and substituting zero gives the mass normalization. Each residue product has positive ratios because shifts preserve order. Its log bound uses the same separated sum as in Section 3 above. Thus \(|b_j|\le C_M|\epsilon|(1+x_j)^{-M}\) and \(|b_0-1|\le C|\epsilon|\). This also covers the empty list, where \(N=1\), \(v_1=\mu_1\), \(d_1=\mu_1^2\).

### 5. Compactness, positivity and exclusion of unwanted critical points

For each fixed \(m\), take the decay exponent in the residue estimate larger than \(B_m+2\). The \(C^m\) error is then uniformly \(O_m(|\epsilon|)\). The constants may depend on the prescription and domain. Only finitely many norms enter the smallness choice for positivity and log-concavity. The uniform first derivative bound and zero traces imply
\[
 |f_n(x)-p(x)|\le C|\epsilon|\operatorname{dist}(x,\partial\Omega).
\]
Use the segment to a nearest boundary point, whose interior lies in the open set even for a nonconvex domain. The uniform Hopf lower bound follows from the smooth compact boundary and strict positivity inside. Thus the signed expansion is a genuine probability density. Symmetry of the killed semigroup gives survival pairing \(e^{-\lambda t}\) with any integral-one eigenfunction of eigenvalue \(\lambda\), even a sign-changing one. Summation gives exactly the specified rational transform.

A diagonal subsequence in the compact embeddings \(C^{m+1}\to C^m\) on a smooth compact closure gives a single limit in every norm. Equivalently one can pass diagonally in the individual coefficients using the uniform rapidly summable bounds. Neither route needs convergence of the permanent arrays or of their normalizers. The limit retains the mass and \(p/2\) lower bound. The exit and survival transforms and real derivatives converge uniformly on compact nonnegative intervals by the common exponential exit tail and \(L^1\) convergence. Their denominators are bounded below there, for instance by \(F_p/2\). Using \(g/F\) avoids a quotient by zero at the origin.

Write \(L_n(s)=s^k\prod_{i=k+1}^n(t_i-s)/(1+t_i)\). For a fixed target sign \(\sigma\) choose \(\epsilon_n=\sigma(-1)^{n-k}|\epsilon|\). Then \(M_n'=\sigma|\epsilon|L_n B_n\), where for \(0\le s\le R\)
\[
 0<\frac{\lambda_1-\eta}{R+\lambda_1-\eta}
    \exp\left[-R\sum_j (\lambda_j-\eta)^{-1}\right]
 \le B_n(s)\le1.
\]
Here \(\lambda_1\) denotes the first *selected* eigenvalue. The estimate follows because the Stieltjes sum is a convex average of \(\mu_j/(s+\mu_j)\). On each compact set the tail factors in \(L_n\) differ from one by absolutely summable amounts. Removing all copies of any fixed target leaves a locally nonzero product there. Passing to the limit in the two inequalities for the absolute value of the derivative gives \(|M'|\asymp_R |L_\infty|\) with the factor \(|\epsilon|\) retained. Analyticity makes both orders identical even at zero by a one-sided comparison. At each nonroot the limiting sign also survives. This rules out added roots, an identically zero derivative, and increased multiplicity. No lower bound on the separation of the prescribed rates entered.

### 6. Strict log-concavity, folding and the limiting level

The Andrews–Clutterbuck gradient modulus gives the Hessian upper bound \(-\pi^2 I/\operatorname{diam}(\Omega)^2\) on taking a directional difference quotient. Smooth strictly convex inner approximations with convergent interior ground states suffice for convex domains with flat boundary patches. See the more explicit gauge approximation in `infinite.tex`. On a smooth collar division by inward distance uses the identity \(f(y,t)/t=\int_0^1\partial_t f(y,ut)\,du\) for zero trace. It loses one derivative. The uniform third derivative estimate therefore controls the full \(C^2\) norm of the ratio error, since \(p/t\) is bounded below. Away from the collar ordinary division suffices. The same estimate applies to \(\log(f/p)\) once the ratio is close to one. This gives a uniform strict margin. In an interval nonzero-integral eigenfunctions are all even, so the folded density has derivative zero at the reflector and strictly negative log derivative away from it.

For the expansion at high rates I get
\[
 (\Delta-z^2)(e^{-zt}a)=e^{-zt}(\Delta a-z(2\partial_t+\partial_t\log J)a).
\]
The stated recursion and signs agree. The residual is bounded in \(L^2\) by \(O(|z|^{-m})\), and the homogeneous Dirichlet correction costs two further powers for \(|\arg z|<\pi/6\). The radius-\(z/4\) disks about positive \(z\) stay in that sector. Cauchy estimates thus improve the derivative remainder by one power. The first nonzero inward trace derivative is nonnegative and positive on a set of positive surface measure, counting measure in dimension one. The Laplace factorial cancels the Taylor factorial. Thus the leading term of \(M(z^2)\) is exactly \(z^{l-1}/B_l\). A first nonconstant term forces an eventual nonzero derivative sign. This proves the stated superpolynomial convergence. It does not cover densities flat to all orders on the whole boundary.

**Optional strengthening for the constructed infinite laws.** For these particular laws the convergence is exponentially fast in \(\sqrt s\). For fixed real \(s\ge0\), pass to the limit using \(D_N(s)\ge\prod_{j\le N}(1+s/(\lambda_j+\eta))\) and the Stieltjes sum at most one. This yields
\[
 |M'(s)|\le |\epsilon|s^k
 \frac{\prod_{i>k}(1+s/t_i)}{\prod_{j\ge1}(1+s/(\lambda_j+\eta))}.
\]
The log numerator excluding the polynomial factor is \(o(\sqrt s)\), by dominated convergence after division by \(\sqrt s\) using \(\log(1+u^2)\le2u\) and \(\sum_{i>k}t_i^{-1/2}<\infty\). The log denominator is at least \(c\sqrt s\) for large \(s\), since \(\lambda_j+\eta\le Cj^2\) and all \(j\le\sqrt{s/C}\) contribute at least \(\log 2\). Thus \(|M'(s)|\le C'e^{-c'\sqrt s}\). Integration to infinity, reducing the constant in the exponent, gives \(|M(s)-B^{-1}|\le C''e^{-c''\sqrt s}\). The corollary identifies \(B^{-1}\). The argument needs the constructed product bounds and does not upgrade the corollary for arbitrary smooth densities.

## II. Independent checks of `infinite.tex`

- **Necessity and sampling.** The same split gives polynomial growth on the half-plane \(\Re z>1\). The disk map \(1-2/z\) gives weight \(2/z\) for large real \(z\), preserving orders. Excluding zero from the sampling sum is correct. A constant graph identifies an exponential exit law with the ground eigenvalue because the positive first survival coefficient remains after any fixed positive time. Spatial identifiability is not asserted.
- **Product and support.** Each repeated \(q_i\) supplies a double zero in \(s\) and the sign at imaginary arguments is \((-1)^{k+1}i^{2k}=-1\). The bump transform is positive there. The tail sinc factors have no imaginary-axis zeros. At the ground frequency the small support and the strict threshold on the tail avoid zeros. For \(x^2\le2\), the alternating series gives \(\operatorname{sinc} x\le1-3x^2/20\), so the paired bound is at most \(\exp((2-24\cdot3/20)x^2)\). For larger arguments the bound \((9/4)|x|^{-20}\) works. Simultaneous truncation of the two products is essential for uniform domination. The support radius is at most the bump radius plus \(24\sum_{i\ge N}1/q_i<\rho\). Weighted Fourier inversion then proves smooth convergence with that common support. The kernel works for arbitrarily clustered roots.
- **Wave and localization.** Free wave propagation stays inside the designated ball for both signs of time. The two integrations by parts against \(U_s\) and \(p\) give respectively \(\cosh(t\sqrt s)\) and \(\cos(t\sqrt{\lambda_1})\). Interior distributional identities suffice. The Laplacian modification multiplies the exit pairing by \(1+2s/\lambda_1\) and the ground projection by \(-1\). The factor \(s\) lost when passing to the mean gives exactly the required order at zero. Compact support makes the positivity argument valid on rough domains. Conversely a signed perturbation supported a fixed positive distance from the boundary changes \(F\) by at most an exponentially small term in \(\sqrt s\). A different common height at unbounded rates would require a term of order \(1/s\), proving the localization obstruction.
- **Moving the common level.** The identity \(AR_s1=1-sR_s1\) gives the displayed resolvent formula including at zero. The sign choice of the ground projection makes the source coefficient positive on either side of the singular level. On the orthogonal complement the inverse is uniformly bounded by the first spectral gap. Interior regularity gives positivity on a fixed closed ball containing the forcing. For the negative part \(v\) the weak equation reads \(-\|v\|_2^2+m\|\nabla v\|_2^2=0\). The restricted Rayleigh infimum is strictly larger than \(\lambda_1\) by compactness and positivity of the unique ground state. This forces \(v=0\) when \(m^{-1}<\Lambda\). Each component outside the ball meets a positive neighborhood of the ball, by following a path in the connected open domain to first contact. Superharmonicity gives strict positivity throughout. The unnormalized integral tends to one. For shifted levels the laws tend to \(p\), whereas the central realizing law differs from \(p\). The text appropriately makes no continuity claim through the central level.
- **Convex and interval cases.** The gauge approximation and the argument in Section I.6 justify the stated concavity improvements. For the folded realization take a symmetric ball and even bump. The perturbed density at the central level stays strictly concave on the compact support, and near the absorbing endpoint the shifted solutions satisfy \(f''=-f/m\). The endpoint comparison against \(\lambda\sin(\lambda x)\) correctly uses normalization \(1-\cos(\lambda L)=1\) and nonnegativity to give \(\lambda L=\pi/2\). Analytic continuation across the entire interior is needed. The claim is made for densities up to equality almost everywhere.
- **No attained minimum.** The supporting-plane example uses the correct direction of comparison for exit times. The geometric tail contributes at least \(1/(2e\sqrt s)\), making the mean tend to zero while remaining strictly positive. The sum of the densities is locally finite in the open set, with no assertion of smooth bounded traces in this example.

## Suggested editorial changes

1. In `critical.tex` specify that \(\lambda_1\) in the selected list denotes its first member, while \(a\) always denotes the ground eigenvalue. The current parenthesis at the end of the selection proof suffices logically, but the companion uses \(\lambda_1\) for the ground state.
2. Add the explicit two-sided compact-interval multiplier estimate from Section I.5. It makes clear why neither the untracked dependence of the fixed points on \(n\) nor sign changes of \(\epsilon_n\) can create a spurious critical point.
3. Normal convergence of the target product uses the reversal of the signs of all positive-root factors, as already done in the limiting display. The uncorrected \(P_n\) need not converge due to alternating signs. Preserve the sign convention if restructuring.
4. When describing the corollary, distinguish the general superpolynomial statement for finite boundary order from the optional exponential refinement for the constructed family. For the latter the direct argument above is short.
5. In `infinite.tex`, the positive sample-rate convention, the restriction of localization to the central level and the distinction between interior and boundary smoothness are in place in the reviewed version.

I found no mathematical repair required before further independent scrutiny. The proposed refinements make the proof easier to check and strengthen the quantitative conclusion for the constructed examples.
