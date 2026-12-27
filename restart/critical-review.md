# Mathematical audit of uniform critical-rate interpolation

I reviewed the source initially at SHA-256 `c1d309c209a2dc7507afeb423d3dbb13f691ecc33678521b0d1b9cc8ef528922` against the definitions and proofs in `physics.tex`, `extrema.tex`, `fixed.tex`, `delay.tex` and `paidfixed.tex`. I found no fatal error in the three theorems. I corrected the compactified argument of the reciprocal in the high-rate proof, supplied the missing direction in the padding-ratio estimate, and placed the universal starting-law quantifier before its conditional. The mathematical conclusions are unchanged. This is an internal proof check without a priority assessment.

## Integration with the surrounding manuscript

At the time of review `physics.tex` inputs `extrema`, `fixed`, `delay`, `paidfixed` and `paidcontacts`, without an input for `critical-uniform`. The new text belongs after the delayed count in `paidfixed`. Use the determinant on the cyclic subspace, as in `extrema`, even when the scalar survival fraction cancels. The opening sentence of the new subsection specifies this setting through \(D=(r+\alpha)C\), \(d=S-1\), and \(B=B_p\). A further explicit reminder would help because `delay` temporarily uses the determinant on all states. In `fixed`, the prescribed level is the common *global optimum*. In the new instantaneous theorem the common value is the *uninterrupted mean* \(M(0)\), which need not be an optimum. There is no sign conflict. The option fixing the slowest survival coefficient is also distinct from fixing the optimum value.

The delayed count in `paidfixed` is used for multiplicities and excludes extra critical rates. The denominator there is the denominator of the reciprocal delayed mean, not the hit transform. In particular a hit numerator with a negative Taylor coefficient does not invalidate the count. The parity result is an attainable worst-case bound over laws on an appropriate path, with the uniform upper bound on every fixed chain. It does not make the even-case sharp constant available on every chain. If all states have positive killing rates then \(a_0=pq\) stays uniformly positive, in which case the argument below gives the stronger \(H T_m=O(1)\) for even \(m\) as well. Thus boundary degeneracy of \(pq\) is a real mechanism.

## Instantaneous interpolation

After subtracting the limit of a nonconstant ratio the numerator degree is \(e<d\). Its leading asymptotic term at infinity is a nonzero multiple of \(x^{d-e}\) for \(x=1/(r+\gamma)\), so the derivative has exact order \(d-e-1\) there. For finite roots translate by \(-\alpha\). When \(e=0\) the derivative is nowhere zero. Otherwise \(P'/B'\) has numerator degree \(e-1\) strictly less than its denominator degree, hence is nonconstant. The Rolle reduction from `extrema` gives at most \(e\) finite derivative zeros, including the translated endpoint. This proves the total bound \(d-1\). The Taylor positivity at \(-\alpha\) follows from the strict spectral gap for all the non-Perron factors of \(D\), grouping conjugate roots. These are strict inequalities and persist in a neighborhood.

For the compactified interval, multiplying both polynomials in \(G_B=(D-rB)/B\) by \(x^d\) removes the apparent singularity because the two leading terms in \(D-rB\) cancel. The denominator equals one at \(x=0\) and is bounded away from zero at the base on the compact interval. Finite-coordinate derivative orders are preserved since \(dx/dr=-x^2\ne0\). The simplex divided-difference formula uses the correct factor \(1/(j-1)!\) even at repeated nodes. Sorting the compactified nodes gives a continuous representation of multisets. Different orderings give equivalent vanishing conditions and the local solution is unique.

In a monic tangent direction \(V\), \(\deg V\le d-1\), the differential of the reciprocal mean is \(-(r+\alpha)V/C\). This is nonconstant for nonzero \(V\), since its value at \(-\alpha\) is zero. The mean normalization imposes \(V(0)=0\), hence the extra derivative zero on \((-\alpha,0)\). The residue normalization imposes \(V(-\alpha)=0\), giving the extra derivative zero at \(-\alpha\). Either violates the compactified count after imposing the \(d-1\) nodes. Inverse norms are bounded uniformly by compactness. The differentiation with respect to \(B\) in the divided differences is continuous through collisions by the simplex formula. Thus the contraction proof gives a single neighborhood radius and a uniform smallness bound for both signs. The fixed linear right inverse for \(B\) preserves total mass since its inputs have degree at most \(S-2\).

The scalar normalization excludes \(B=C\). Constancy of \(G_B\) would force this equality by evaluation at \(-\alpha\). In the slow-mode normalization \(G_B'(-\alpha)=1/(1+\epsilon)-1\); in the mean normalization \(G_B(0)=1/(1/\alpha+\epsilon)\). Either gives the opposite sign to \(\epsilon\) for the derivative of \(G_B\) immediately left of zero. No critical point is left over there. Passing through the order-\(j\) zero and reciprocating gives the stated sign. Cancellation of a degree-\(l\) common factor would reduce the count by at least \(l\), since the reduced survival numerator is strictly stable at zero and the same infinity argument applies. For reduced degree one the mean is constant. This also handles \(d=1\), with the empty interpolation list.

## Local cost with a delay

The regular part of the compactified derivative is
\[
 A'_B+h\,\partial_x[(A_B(x)-A_B(0))/x].
\]
The apparently singular quotient is analytic in both arguments by integrating \(A'_B(tx)\) for \(0\le t\le1\). At the base the regular part is zero for all small \(h\). Its \(C^{d-1}\) norm is uniformly \(O(\|B-C\|)\). Differentiating the elementary divided difference of \((x+t)^{-1}\) gives the sign \((-1)^{j-1}\) and precisely \(T_j\) for the \(x^{-2}\) term. This yields the lower bound on the coefficient distance by \(A_B(0)\asymp1\) and \(h\asymp H\). The order at \(r=0\) is preserved, including if all nodes coincide there.

The original one-sided inequality \(T_i/T_{i+1}\le x_{i+1}\) controls prefixes up to \(m\). For the added negative-rate nodes one needs the opposite direction. The inserted ratio identity gives \(T_{i+1}/T_i\le2/x_{i+1}\), uniformly bounded for those added coordinates. Taking \(h,hT_j\) as independent parameters makes the divided-difference residual regular even at the limiting compactified nodes. The target list does not contain actual infinity nodes in this delayed theorem. Its closure is used solely for uniform control of the linearization. The \(d\) compactified derivative constraints give an invertible differential because the degree bound is \(d-1\). On substituting the true parameters all of them are \(O(HT_m)\). The sign of the right-hand side and the factor \(A_B(0)\) agree with direct differentiation.

Applying the delayed count after translation requires positivity only of the Taylor coefficients of the reciprocal denominator. \(B\) and \(1+Hr\) have that property near the stated base. The reciprocal does not vanish on the interpolation interval for sufficiently small perturbations, since the instantaneous compactified reciprocal is then uniformly close to \(\alpha>0\). If \(B,D\) cancel, the list of possible monic divisors is finite. A divisor occurring arbitrarily close to the base must divide \(C\), by continuity of polynomial division. Its complementary factor in \(C\) remains strictly stable relative to \(-\alpha\), justifying the translated reduced count. This proves full degree.

## Global high-rate bound

The identity \(1-F=(1-\gamma x)p(I-xP)^{-1}\mathbf1\) follows by \(Q\mathbf1=-q\). Thus \(G(x)=G_B(1/x-\gamma)=(1-\gamma x)J(x)\), analytic in a disk uniform over the probability simplex. The notation matters: \(G_B(-h)\) in the original rate variable is generally not comparable to \(pq\) when \(pq\to0\). The amended proof uses \(G(-h)\) in the compactified variable from the outset. The nonnegative series for \(J\) comes from \(F/x\) and the geometric expansion of \(1/(1-F)\) at zero. Uniform convergence on a fixed small disk follows from finite-dimensional boundedness and \(F=O(x)\) uniformly over laws.

Logarithmic differentiation of \(1/M_H\) gives
\[
 \frac{J'}J+\frac{H}{x[x+H(1-\gamma x)]}=\frac{\gamma}{1-\gamma x}.
\]
The second term alone yields \(H(1-\gamma x)^2\le\gamma x^2\), so even arbitrarily large delays are covered before replacing \(H\) by \(h\). At the smallest \(x_1\), positivity gives \(J(x_1)-a_0\le x_1J'(x_1)\le Cx_1J(x_1)\). This forces \(a_0>0\), without a uniform lower bound. Once \(h\le x_1\), \(|J(-h)-a_0|\le J(x_1)-a_0\), hence \(G(-h)\asymp a_0\).

The derivative of \(xG/(x+h)\) is \(K'+hG(-h)/(x+h)^2\). This sign is crucial for the parity claim. In \(L_n\), after \(j\) differentiations the consecutive absolute term ratio is at most \(h/x\). The lower bound for the \(a_n\) contribution for \(n\ge j\) follows from \(1-h/x-\gamma(j+1)x\ge1/2\) after raising the rate cutoff, uniformly for \(j\le d\). The sole lower-index contribution is \(-\gamma a_{j-1}\). Since the simplex volume contributes \(1/(j-1)!\), the prefactor is \(j\), not \(1\). Putting \(Z=hG(-h)>0\) gives
\[
 a_j\le 2\gamma a_{j-1}+(2/j)Z U_j,\qquad
 ZU_j\le j\gamma a_{j-1}\quad(j\ \mathrm{odd}).
\]
The first bound iterates to \(C(a_0+Z U_j)\) because \(U_{i-1}/U_i\le x_i+h\). For odd \(j>1\), absorb \(C ZU_{j-1}\) into the left using the same ratio. This yields \(ZU_j\le C a_0\) before division by the potentially tiny \(a_0\). No lower bound on separation or on the individual coordinates of the starting law is needed. All constants are uniform because the delayed count bounds \(m\le d\).

## Sharpness for even lists

The nearest-neighbor path has \(m+1\) effective states, since the successive supports of \(Q^j\mathbf1\) grow by one. At its last-site law the numerator of \(G\) starts at order \(m\) with coefficient one. The denominator has constant coefficient one. Its changes contribute to the differential only at order \(m\) and above. For the first \(m\) coefficients the Jacobian is lower triangular with unit diagonal. The inverse direction for varying the constant coefficient has entries \(1,\ldots,m\) followed by \(-m(m+1)/2\). Indeed the first \(m-1\) coordinates of \(vQ\) vanish. Hence for \(i<m\) the coefficients \(vP^i q\) equal \(\gamma^i\), matching the first \(m\) coefficients of the denominator at the last-site mass. This check includes \(m=2\).

I tested the asymptotics against clusters and wildly separated nodes by keeping \(x_1\) independent of \(t=x_m\). The inequality \(T_{m-1}^{-1}\le x_1^2 t^{m-2}\) gives both \(h=O_A(t^m)\) and \(h/x_i=O_A(t^{m-1})\). This latter bound is necessary when the smallest coordinate becomes extremely small. It persists under one \(u\)-derivative. On a box with \(u\) bounded away from zero and \(b_i\) bounded, the analytic coordinate inverse gives \(g_m=1+O_A(t)\) and the same estimate for its parameter derivatives after subtracting one. \(G(-h)/(At)-1\) and its derivatives are \(O_A(t)\) by the series at zero. The analytic divided difference in \(K-G\) is uniformly bounded with any fixed number of \(x\)-derivatives on a small disk, including under parameter differentiation. Therefore the error after dividing by \(t\) is \(O_A(t^{m-1})\). Terms with \(j<i<m\) cost \(O(t^{i-j})\) in the divided equations. The error from \(g_m-1\) costs \(O_A(t^{m-j})\), and higher terms cost \(O_A(t^{m-j})\) there. In the last equation all residual errors are \(O_A(t)\). The simplex argument eliminates any inverse separation.

The leading last equation has sign minus because \(m\) is even. Its coefficient \(tT_m/T_{m-1}\) is in \([1,2]\). The remaining equations have diagonal \(1,\ldots,m-1\) and bounded final column. Their leading solutions and inverse norms are bounded independently of \(A\). Thus choose \(A\) large enough for the positive direction first, then \(t\) small enough for the contraction and to dominate the \(O_A(t^2)\) inverse-coordinate remainder. This order of choices prevents circularity. Saturation of the delayed count then excludes extra nonnegative roots. The odd case follows directly from the local theorem.

As an independent exact-arithmetic check, for coincident roots I used the identity from `paidfixed.tex` with \(N=m+1\) odd, \(P=(r-R)^N\), \(\zeta=100/R\), and
\[
 H=\frac{D(-\zeta)}{\zeta[D(-\zeta)-P(-\zeta)]},
 \quad M_*=1/\zeta-H,\quad B=\frac{M_*D+HP}{1+r/\zeta}.
\]
For \(m=2,4,6,8\) and \(R=10^6,10^{16}\), exact rational arithmetic on the specified paths yielded zero division remainder, positive normalized starting weights, positive \(H,M_*\), and the identity \((1+Hr)B-M_*(D-rB)=H(r-R)^N\). In these eight cases \(H R^m\) lay between \(0.00995\) and \(0.01001\). These checks cover examples with full multiplicity; the uniform separated-list and collision proofs above are the general argument.

## Conclusion

The three results withstand this adversarial check. The even-case example genuinely lies near the simplex boundary, while the sharp local result applies near the quasi-stationary law. These regimes answer different questions. No proof of priority or general formal verification is implied by this report.
