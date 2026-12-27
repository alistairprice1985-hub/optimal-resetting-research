# Referee report on the shorter-arm bound

I reviewed the 22:08 UTC version of `extensions/asymmetric.tex`, the 22:02 UTC `extensions/side-pole.tex`, and the supporting parts of `junction/junction.tex`, `length.tex`, `gap.tex`, `optical.tex` and `variable.tex`. This is a mathematical audit, with no claim about priority.

**Verdict.** I found no mathematical counterexample or fatal gap. The Cauchy permanent calculation survives repeated stationary rates, a complex anchor, coincident spectral points on the two arms, and arbitrarily close poles. The slow-mode estimate survives arbitrarily small junction-to-target distance, including when the first arm also has slow modes. The constants can be fixed independently of both reflecting lengths. I agree with the stated stronger order for all fixed positive lengths, uniformly even as the shorter length shrinks.

**Integration.** The 22:08 UTC main file includes both new arguments. Package both auxiliary sources under `../extensions` or adjust the relative paths for submission. The active lower-bound source is `variable.tex`. The earlier equal-length construction in `lower.tex` is outside the current include tree.

## 1. Analytic setup and uniform constants

- Keep the two scales distinct. In the one-segment lemma the poles are in the original rate variable, with \(R=Z^2\), \(T=Z/\tau\ge10\). In the slow-mode argument the units are \(t=Kr\), so a pole at \(-\mu\) there corresponds to \(-\mu/K\) in the first argument.
- The transfer identity, upper anchor and growth estimates used here are consistent. The rate-two-scale logarithmic slope at \(R\) is \(3/2\) for \(W_0\). The worst term loses one power of \(r\), giving \(RM'(R)/M(R)\ge1/2\). Splitting the longer path half into four pieces yields at least four contributions of \(1/2\) at \(r=384\), because their lengths are at least \(1/8\). At \(b=0\), use \(W=0\), \(S=V\) and the one-piece argument. The proof does not require either arm density to extend across a junction.
- The small-arc argument provides \(z_*\) with real part at least \(\tau/2\), imaginary part at most \(\tau/4\) in modulus and modulus at most \(\tau\). Thus \(w=z_*^2/\tau^2\) satisfies the stated restrictions, even \(\Re w\ge3/16\). The factor \(T^{-2}\) in \(f'(w)\) is absorbed by enlarging the constant in \(e^{-CT}\). Jensen at \(Z\) gives an absolute upper bound on the mean negative log, since the positive log mean is bounded and the center value is at least one half.
- For finite reflecting lengths the compact Green operator with kernel \(\min(x,y)\) is injective. One can see injectivity by integrating the square of the tail integral. Thus the spectral mixture is discrete with no zero-eigenvalue atom. In rate coordinates its poles are simple and finite in bounded disks. If a mode has zero weight it can just be omitted. On compact subsets avoiding the poles the series converges normally, by comparison of its tail with its value at a positive argument. These facts license meromorphic continuation and the residue theorem. No continuation of the stochastic expectation itself across negative rates is required.
- At \(|z|\le32\), the factor for a cleared pole \(b=\mu/\tau^2\) converts \(a/(z+b)\) exactly into \(a/(1+b)\). For the omitted poles \(b>100\) the comparison ratio is at most \(101/68\). The factors left over cost at most \(32^m\). For each nonzero path coefficient \(u\) the logarithmic slope \(tu'(t)/u(t)\) is nondecreasing. Thus fixed-factor growth at \(R\) bounds growth at the smaller scale, with no hidden dependence on small \(b\) or \(c\) in the geometry. The factor \(32\) on the term linear in the complex rate is absolute. Comparing positive terms at \(\tau^2\) and \(R\) indeed loses at most \(T^2\), including in the product of both arm responses.
- \(B(1)>0\) even if the unselected arm is absent, since \(V>0\) and \(S>0\). Also \(Q(0)>0\), and \(B_0(0)=Q(0)V(0)/M(R)\) or \(Q(0)S(0)/M(R)\) is strictly positive. Thus the extracted zeros have strictly negative locations. The Jensen radii 28 and 18 centered at 1 reach only modulus 29 and cover the full relevant segment, including \(-16\). The degree cost is bounded by \(C(m+1)/\log(28/18)\). Divide out the zeros with full order, including any zeros shared with \(Q\). The real quotient is nonvanishing on the segment, so multiplying by the same product yields one weak sign. This only needs to hold along the negative real segment.

## 2. Independent verification of the permanent test

Let \(P=P_*\), \(p_i\) denote the unnormalized omitted-column permanent, and \(D=\prod(z-x_i)\). First take distinct positive nodes. Pair a bijection omitting column \(i\) with the one replacing its use of column \(j\) by column \(i\). If the old product is \(u\) and the row has root parameter \(b\), the new product is \(u(x_j+b)/(x_i+b)\). The difference divided by \(x_i-x_j\) is \(u/(x_i+b)\). A constant row contributes zero. Summing over all other columns counts every root row exactly once in each original bijection. Hence
\[
 \sum_{j\ne i}\frac{p_i-p_j}{x_i-x_j}
 =p_i\sum_b\frac{1}{x_i+b}=p_i\frac{P'(x_i)}{P(x_i)} .
\]
The sign agrees with the Laurent expansion. After dividing by the common normalization, the simple coefficient at \(x_i\) is
\[
 \frac{P(x_i)}{D'(x_i)}
 \left[\omega_i\frac{P'(x_i)}{P(x_i)}
 +\sum_{j\ne i}\frac{\omega_j-\omega_i}{x_i-x_j}\right]=0.
\]
The argument also covers \(k=1,d=0\) with empty permanent one. For an independent arithmetic check I enumerated the bijections over rational nodes \(x_i=i/k\), repeated root parameters \((1+\lfloor j/2\rfloor)/3\) with \(j\) starting at zero, and extra column \(w=3/7\) for \(1\le k\le6\), \(0\le d<k\). All 203 simple-coefficient identities, the extra normalization and the bounds on the new weights passed in exact rational arithmetic. The algebra above is the general proof.

For the extra column the permanent omitting \(w\) is the *sum* of the old minors by expansion along the new constant row. Normalize by this sum rather than by the sum of all the new minors. No complex normalizer can vanish. Each new minor omitting \(i\) has the old minor as one summand. Each of the other \(k-1\) choices replaces a single old column by \(w\). The inequality
\[
 |b+w|\ge (b+|w|)/\sqrt2\ge (1+b)/(4\sqrt2)
\]
justifies both the constant six and \(|P(w)|\ge6^{-d}\). The same algebraic cancellation holds at \(w\) even with complex weights. Since the coefficient of the double pole there is \(P(w)/D(w)\), multiplying by \(f\) gives exactly \(f'(w)P(w)/D(w)\) as residue. In particular a stray term involving \(f(w)\) is absent.

For repeated positive nodes, perturb distinct copies in the kernels alone. The products of the row values and old normalizer are continuous, with normalizer positive at the limit. Integrate each kernel around a fixed small circle enclosing a cluster and no other pole. The limit integral is zero. This proves vanishing of the kernel residue even if the cluster has higher-order poles. At a cluster of multiplicity \(a\), the limiting kernel has order at most \(a+1\), and \(f(z)-f(x)=O((z-x)^{a+1})\) since the derivative vanishes to order at least \(a\). These two facts prove the product cancellation. It would be incorrect to perturb the nodes and assume the perturbed points remain stationary for the original function, but the draft does not need that step.

## 3. Sign, coincident poles and contour control

Inside the relevant disk one should explicitly view the two integrands as
\[
 (A_0+B_0\rho_j)\frac{P_0}{D}
 \begin{cases}
 \sum_i\omega_i/(z-x_i),\\
 (z-w)^{-1}((z-w)^{-1}+\sum_i\gamma_i/(z-x_i)).
 \end{cases}
\]
This identity resolves the coincident-pole case. The first factor has at most a simple pole per location, even if both arm admittances have a pole there. All multipliers are regular at negative spectral points. At \(-\nu\), \(D(-\nu)\) has sign \((-1)^k\), the first sum is strictly negative, and \(P_0B_0\) has fixed weak sign. If any residue vanishes because of the latter factor, the corresponding second residue vanishes too.

Write \(U=\sum_i\omega_i/(\nu+x_i)\ge1/(1+\nu)\). After removing the common residue factor the second multiplier has modulus at most
\[
 \frac6{1+\nu}\left(\frac6{1+\nu}+6k U\right)
 \le 36(1+k) U.
\]
The first has modulus \(U\). Thus summation introduces no inverse separation, even when a spectral point is extremely close to zero.

On the annulus, \(|z-x_i|,|z-w|\ge7\) and the factor \(|P_0|\le16^d\) is absorbed in \(e^{C(m+1)}\). The term \(B(1)\rho_j(\tau^2)\), not a bound on the bare mass of the second arm, is sufficient. For \(\nu\le32\) translate the annulus into a radius-48 disk to bound the area integral of the inverse distance. For larger \(\nu\), \(|z+\nu|\ge\nu/2\). Summability of \(a_\nu/(1+\nu)\) permits integrating the absolute series. Polar coarea selects a single circle controlling both integrands, avoiding the finite set of pole radii. No principal-value estimate or uniform distance from the negative spectrum is needed. The resulting inequality is
\[
 k\log(7/2)\le C(T+m+1)+2\log k+2\log T.
\]
The logarithms are absorbed because \(T\ge10\) and \(2\log k\) can be bounded by half the left side plus an absolute constant. The derivative anchor excludes a flat objective. This proves the one-segment lemma without either gap assumption.

## 4. The slow mode and the side-pole argument

The scaled thresholds are \(\eta=1/32000\) and \(s=\eta/32\). They agree with \(A=4000\) in the low-rate lemma. I checked its rough constants. The inequality \(u^3/(3K)\le K^2+5Ku+8u^2\) fails at and above \(30K\). For smaller \(u\), the right side is at most \(7351K^2\), and the mean estimate costs at most \((1+60+120+3600)K\). The minimum of \(2v^2-502Kv-64000K^2\) exceeds \(-10^5K^2\), and at \(530K\) it is positive and increasing. The resulting lower bound on \(cK^3\) is at least \((360\cdot124\cdot40\cdot10^5)^{-1}>10^{-12}\).

The eigenfunction point \(X\) may belong to an artificially killed subinterval. In scaled time the density is at least \(1/K\), so the sine test at cutoff length \(\pi\sqrt{K/s}\) has Rayleigh quotient at most \(s\). Testing the killed semigroup on its positive principal function normalized at the maximum gives the survival lower bound from \(X\). For the original segment killing only at the attachment this lower bound still holds by containment. Starting at \(x\in(0,X)\), the event of reaching \(X\) before zero and then surviving an additional time \(u\) is contained in survival to time \(u\), regardless of how long reaching \(X\) took. Thus the factor \((x/X)e^{-su}\) in `side-pole.tex` is correct without a separate time-loss factor.

For clarity the limit passage in that file can be justified in one line by writing, for the original reflecting solution in the scaled variable,
\[
 \frac{1-f_t(x)}{tx}=p_2(t)-\frac1x\int_0^x(x-v)(w(v)/K) f_t(v)\,dv.
\]
On a compact disk within \(\Re t>0\), the last term is bounded by \(x/2\) since \(|f_t|\le1\). Cauchy then passes each derivative at \(s\) to the limit. For each fixed \(x>0\) differentiating the survival integral is valid by exponential domination. This yields the Taylor coefficient lower bound \(1/[X(2s)^{j+1}]\). Substituting \(1/X\) for \(1/\ell_2\) in a direct first-eigenfunction residue estimate would be unsafe on a very long arm. The survival proof in the draft correctly avoids that substitution.

The polynomial comparison near the large scale uses only the path factors. Their negative-real zero products have zeros at distance at least one by the scaled energy bound. The fixed-factor estimate controls \(\sum T_*/(T_*+\theta_\nu)\) because \(\log(1+x)\ge x/2\) for \(0\le x\le1\). The derivative-product estimate and the integral representation of \(P^{(j)}\) give the stated relative bounds. No reflecting gap is used for the right-half-plane estimate. On the small-anchor disk, \(5+6/\sqrt s\le1/(8s)\) holds even for the larger threshold \(s=\eta\). The transfer identity for complex \(t\) in this disk follows by analytic continuation of \(F(t/K)(1+tm(t))=1\) from the positive axis. Thus an implicit division by \(F\) introduces no pole there.

The identity \((S^2Y')'=S\mathcal J(Y)\) has the stated sign, and \(m=m_0+cY\) explains the factor \(1/c\) in the integrals. The condition \(\mu_1>\eta\) ensures \(|p_1|\le4/\sqrt\eta\) on \(|t|\le\eta/2\), yielding \(|U-1|\le3\eta+8\sqrt\eta<0.045\). The same applies to the truncated fast mixture. The disk \(|t-s|\le8s\) lies in \(|t|\le9\eta/32\), strictly inside \(\eta/3\). Thus every primitive defining the approximant is holomorphic across that disk, whereas the actual solution is only used on the smaller comparison disk \(|t-s|\le s/4\). No estimate of the true solution on the negative poles is needed. The initial values of the approximant are bounded at \(s\) independently of \(c\).

## 5. Both arms slow and a vanishingly small target arm

This is the part most susceptible to a hidden factor of \(1/c\). At the real point \(s\), if \(|J(s)|<B_*/2\), then \(J_0(s)\le J_0(s)/2+c/2+Cc\), so \(B_*/c\) is absolutely bounded. On the slow support \(q\ge1/\eta\), \(S(s)q/(1+sq)\ge1/(\eta+s)\) and \(S'(s)\le1\). The square integral therefore dominates \(2p_l(s)\), giving \(p_l(s)=O(c)\). The same integral shows \(0\le J_f(s)\le J_0(s)\). Integrating the derivative of the numerator in the square introduces only \((1+tq)S''(t)\), since the other terms cancel. Consequently the small-disk bound on \(J_f\) uses only the fast spectral cutoff. On the right-half-plane region, the comparison factor \(q/(1+sq)\le1/s\) works without that cutoff.

In the smaller comparison disk, \(|p_l(t)|\le(4/3)p_l(s)\), and \(|p_2(t)|\le(4/3)p_2(s)\). Hence the discarded term \(t(W/c)p_l p_2/U_f\) costs \(O(c)\), including when first- and second-arm poles nearly coincide. The construction does not try to continue this discarded product across its poles. On \(|t|\le\eta/3\), \(H=S/U_f\) is analytic, uniformly bounded with a bounded derivative, and is strictly positive on the real diameter. Splitting \(H p_l/c\) at \(\mu=\eta/3\) is legitimate. Its small-pole residues are positive. The analytic remainder costs \(O(1)\) since \(\sum a_\mu/c\le(\eta+s)p_l(s)/c=O(1)\), and the remaining denominators have modulus at least \(5\eta/96\) on the approximation disk.

There is no cancellation of Taylor coefficients: every positive pole residue contributes sign \((-1)^j\) to order \(j\) at \(s\). For \(j\) least with \(4^j\ge1+4sC_1X\), the ratio of the analytic-background term to the lower bound is at most \(1/2\). Accordingly
\[
 E+c\ge (4sC_2X)^{-1}8^{-j}
 \ge (32sC_2X)^{-1}(1+4sC_1X)^{-3/2}.
\]
This gives the claimed exponent \(5/2\) and an absolute \(C_3>0\). The small-target threshold \(c_*\) can be chosen afterwards, strictly below \(\min(1,C_3/2)\). The large-target proof then uses this fixed value, since \(c/(c+X)\ge c_*(1+X)^{-4}\). This order of choices removes any circularity.

## 6. Closing the count and the converse

For \(0<L_-\le 1\), the direct comparison with density \(K\) gives the stated upper bound for \(m\). With \(u=Z\sqrt K L_-\) and \(T=10\max(1,\sqrt u)\), one has \(10\tau\sqrt K L_-\le\sqrt u\). Thus the constant term in the stationary count really is uniform as the segment disappears. It is essential to use this branch before invoking the low-rate \(O(\log(2K))\) count, as the latter alone could lose the claimed order. If a segment is omitted the one-segment lemma remains valid with empty product \(Q=1\).

For \(L_-\ge 1\), the small spectral count only needs the shorter segment. The clipped linear test yields the tail estimate and \(L_-\le2\sqrt{K/s}\) in the gap case. The proposed \(\tau\) is admissible from \(Z\sqrt K\ge1\). The two terms in the one-segment bound are then of order at most \((KR)^{1/4}\sqrt{1+\log(1+L_-)}\). Replacing \(L_-\) by its minimum with \(\sqrt K\) costs an absolute factor since \(s\) is fixed.

In the slow case \(X\le\min(L_-,\pi\sqrt{K/s})\) gives the desired logarithm. The Blaschke bound for the low anchor costs \(\sum a/\xi\), and the large Jensen bound costs \(\sum \xi/Z_*\). At the small anchor point the distance to the disk boundary is at least \(a/2\), so the quoted pseudohyperbolic estimate is uniform. The Rolle argument applies in the real scaled variable \(t\), and passing to positive square roots preserves multiplicities and order. Cauchy–Schwarz gives the claimed order. The remaining \(O(\log(2K))\) low-rate count is absorbed uniformly even for a bounded shorter arm.

I also checked the revised scaling in `variable.tex`. Write \(L=L_-\), \(b=\min(1,L)/2\). The common core extends to \(X=b\min(n,L/(2b))\), leaving each terminal layer length at least \(b\). The inequalities for \(x/b\) follow by integrating the two bounds for \(1/(b\sigma)\). Thus \(s(X)\ge H_X/2\). For real rates the ideal tail is bounded by \(b^{-1}\min(16z^2,4z)\) by integration and the exponential comparison. The new terminal input \((32z/b)\tanh(32z(\ell_i-X)/b)\) dominates this for every real \(z>0\). For the complex interpolation disk, \(b|f_F'(X)|\le64|z|\) follows uniformly in both lengths from the same input, \(|f_F|\le1\) and \(\Re z\to\infty\). A bound based on integrating the entire terminal mass would have failed this uniformity test. With \(\Re\lambda\ge1/(2d)\), the damping exponent exceeds \(n/(8\varepsilon)\) for large \(n\). A single small \(\varepsilon\) absorbs polynomial factors. Uniform smoothing on the parameter set needs compactness only at each fixed finite pair of lengths.

The scaling \(\kappa_1=2/b,\ \kappa_2=2/(3bc)\) gives \(m=4B/(3b)\), \(B\kappa_1/m=3/2\), \(Bc\kappa_2/m=1/2\). There is no uncanceled \(1/b\) in the normalized formula or the interpolation errors. The invariant lower bound \(a\ge1/12\) is the key to retaining the leading term. The small-\(b\) regime also passes the far-right test: \(P\ge r^2/720\) by the sixth-order cosine hyperbolic term, so \(P/m\ge b r^2/(960B)\). The high-rate threshold \(B/b\) used for smoothing and this bound agree. The main-term positivity argument uses \(r\ge3A_0^2\gamma\), giving at least \(1+2\gamma\) after multiplication by \(1-2D_0\gamma\) since \(A_0^2\ge32(D_0+1)\) and \(2D_0\gamma\le1/2\).

Finally for \(L\le1\), \(H_X=\log2\), and \(n\le\delta K^{1/4}\sqrt L\) gives \(1024B/b^2\le4096 C_*\delta^4 K/(\log 2)^2\). For \(L\ge1\), fixed small \(\delta\) and sufficiently large \(N(K,L)\) give \(n\ge K^{1/5}\), so \(H_X\) dominates a constant times \(D(K,L)\). This is uniform since bounded \(K\) bounds \(N\) independently of \(L\). Then \(1+N(K,L)\asymp\Phi(K,L)\) by the two length regimes. Thus I find no loss in converting the construction to the stated contrast bound.

## Suggested wording repairs

1. Make the one-segment count explicitly a count of *positive real* stationary rates with multiplicities. The displayed shorthand \(\#\{M'=0\}\) in isolation could suggest complex zeros.
2. State that the spectral residues have one weak sign for \(0<\nu\le16\), the only region used. No positivity conclusion was proved for the entire negative axis.
3. Record \(B_0(0)>0\) and insert the one-line local uniform limit identity from Section 4 above. These avoid two unnecessary analytic questions.
4. In the short-arm slow case state that one chooses \(c_*<\min(1,C_3/2)\) after obtaining the absolute lower bound. Avoid reusing \(c_*\) for the main lower-bound constant if possible.
5. The estimates concern finite reflecting segments, without any uniform upper bound on their finite lengths. They do not automatically establish a theorem on infinite reflecting rays with continuous spectral measure.
