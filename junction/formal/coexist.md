# A finite coexistence certificate at the short-arm threshold

AI utilising a research process developed by Alistair David Bates Price.

## Result and scope

`Coexist.threshold_witness` proves the exact arithmetic certificate and the coexistence implication over a linearly ordered field with the unit-interval least-upper-bound property. For the concrete data the kernel checks
\[
    2/9<KL^2<2/9+10^{-12}.
\]
For **every** transfer family satisfying `Coexist.Model` at these data, there is an interior band position \(0<y<Y\) with positive right derivative at rate zero, zero a global minimum, and a positive rate giving exactly the same minimum. This does not count the other possible positive minimizers. The proof needs no assumption that a transition position, extremizer, minimum or continuous selection of minima exists.

The exact values are \(K=10^{224}\), \(L=471404520792/10^{124}\), \(a=L/4\), \(t=10^{-98}\). Thus the excess over \(2/9\) is \(128381918209/140625000000000000000000\). The physical short segment has density one before \(a\), then \(K\). The long segment of length one has unit background with excess density \(K-1\) on \([y,y+t]\). Its excess mass is \(d=(K-1)t\), its total mass is \(n=1+d\), the short mass is \(m=a+K(L-a)\), and \(Y=m/n\). The target path has unit density and \(b=c=1/2\).

**Formal boundary.** Lean verifies the implication from the elementary transfer data itemized below. The construction of the Brownian motion, the identification of its transform with the string solution, analytic regularity of that solution, the spectral theorem, the spatial integral identities and the infinite-contrast limit are outside these modules. A separate theorem `Coexist.Pole.sanity` constructs a rational example satisfying the interface, proving that the hypotheses can hold simultaneously. Its point masses and truncated path polynomials are a test of the abstraction, not a realization of bounded string densities. The physical application uses the analytic bridge below.

## Rebuild

From `junction/formal`, with Lean 4.28.0 and Std, build in this order. The only prebuilt dependency is `../../restart/Compact.olean` with its import `Upper`.

```sh
export LEAN_PATH=.:../../restart
for f in CoexistNumbers CoexistCert CoexistExample CoexistTransition CoexistContinuous CoexistSeries CoexistMoments CoexistJensen CoexistBend CoexistTree Coexist CoexistPole CoexistSanity
do
  lean -j 2 -o "$f.olean" "$f.lean" || exit 1
done
```

The arithmetic uses natural-number products, positive rational arithmetic and kernel reduction with `decide +kernel`. No external calculator supplies equalities to Lean. The endpoint `#print axioms` checks report only `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

- `CoexistNumbers` proves that positive natural fraction pairs map correctly into any ordered field, including cross-multiplied strict comparisons. `CoexistCert` contains all numerical inequalities. `CoexistExample` proves `Sample.exampleCert` by passing the arithmetic through these field lemmas. For the cubic difference use \(H=K(3a)\), so \(m^3-(m-a)^3=3H^2a+3Ha^2+a^3\). Only positive natural data enter the large comparisons.
- `CoexistMoments` gives the initial and final bounds on the long first moment, the short second-moment bound and the upper bound on the long variance. `MomentsOn` asks only for preservation of nonpositive quadratic tests on a support. `MinAvg` records the pointwise bounds on an average of \(\min(x,z)\) when \(z\) ranges over a given interval.
- `CoexistJensen` proves the Jensen inequality from positivity of affine test integrals. It proves the strict positive-rate comparison at the initial position and a uniform lower bound from the path at high rates.
- `CoexistBend` proves the endpoint slope signs, the stationary curvature identity and strict negativity at every position where the initial slope vanishes. These use the arithmetic certificate with a deliberately looser upper estimate on the short derivative.
- `CoexistTransition` proves a compact-interval tube lemma from the least-upper-bound property. It then proves that a jointly sign-stable divided difference which starts strictly positive everywhere and ends negative at zero has an interior parameter where it is nonnegative everywhere with a zero. `CoexistContinuous` proves stability under sums and products and derives strict sign stability from ordinary joint continuity.
- `CoexistSeries` implements exact expansions \(f(y,r)=v(y)+r[d(y)+r E(y,r)]\) with jointly continuous second divided difference. It proves addition and multiplication rules for functions on the full real half-line in this representation. Here \(E(y,0)\) is half the rate second derivative. `Series.transition` rules out contact at rate zero via negative curvature. `CoexistTree` builds the actual four-term transfer expression and proves its zero-jet formulas and its high-rate comparison. `Coexist` ties the pieces together and proves the right derivative directly in the epsilon-delta definition.
- `CoexistPole` and `CoexistSanity` give the auxiliary existence test. They use the single poles \(m/(1+pr)\) and \(n/(1+nyr)\), a short point mass at \(p/m\), both long mass components at \(y\), and the corresponding minimum kernels. The location bound \(p<mL\) is also checked by exact kernel arithmetic.

## Matching the analytic inputs to the model

1. Use \(P=(\cosh\sqrt r-1)/r\), \(S=\sinh\sqrt r/\sqrt r\), \(W=(\sinh(\sqrt r/2)/(\sqrt r/2))^2\), and \(U=\rho_1,V=\rho_2\). The path factors in the main paper are \(V_{\rm path}=S/2\) and \(W_{\rm path}=W/4\). Hence the transfer mean in these modules is
   \[
      P+S U+\tfrac12(S+\tfrac12 r W U)V.
   \]
   The positive series give the lower bounds of `Model.path` and the first coefficients \((1/2,1/24,1/720)\), \((1,1/6,1/120)\), \((1,1/12)\) of \(P,S,W\). No bound on the second coefficient of \(W\) is needed.
2. The segment matrix of a piece of length \(u\) and density \(w\) has entries \(\cosh(u\sqrt{wr})\), \(\sinh(u\sqrt{wr})/\sqrt{wr}\), \(\sqrt{wr}\sinh(u\sqrt{wr})\), \(\cosh(u\sqrt{wr})\), all entire in \(r\) and smooth in \(u\). Multiply matrices for the two short pieces and the three long pieces. With orientation from the attachment, the reflecting condition gives \(\rho=E/(rD)\) using the bottom entries. The factor \(r\) divides \(E\), and \(D\ge1\) for \(r\ge0\), including at \(y=0\). Joint continuity of the two divided differences through zero follows by integrating the first and second rate derivatives on the segment from zero to \(r\). This verifies the regularity needed by `Series.Good` on every nonnegative rate, without uniform estimates as \(K\) varies.
3. On a segment with mass \(m\), set \(Z(x)=\int\min(x,z)w(z)\,dz\), using the full speed measure. For the Green operator \(G\) with this kernel, \(Z=G1\). The resolvent expansion of \(\rho=\langle1,(I+rG)^{-1}1\rangle\) gives coefficients \((m,-m\mathbb E Z,m\mathbb E Z^2)\), where expectation uses the normalized speed. Self-adjointness gives the square in the last coefficient. The squared-tail integral for the short first coefficient is
   \[
     mp=\int_0^a(m-x)^2\,dx+\int_a^L K^2(L-x)^2\,dx
     =\big(m^3-(m-a)^3+K^2(L-a)^3\big)/3.
   \]
   This supplies `u0` and `v0`. For the long split use normalized unit-background and uniform-band expectations, with weights \(1/n,d/n\). Each such expectation preserves every pointwise quadratic inequality. The minimum kernel gives \(0\le Z\le mL\) on the short segment and the two `MinAvg` inputs on the long segment. These verify `ShortData` and `LongData`.
4. The nonnegative spectral measure of \(G\) at 1 has mass \(m\) and first moment \(mp\). If \((A+Bt)(1+rt)\le C\) at every \(t\ge0\), divide by \(1+rt>0\) and integrate to get \((A+Bp)m\le C\rho(r)\). This is precisely `Stieltjes`, used for each arm, with \((n,q)\) on the long one. Lean chooses \(A=1+2rp,B=-r,C=(1+rp)^2\). The test reduces to the nonnegative square \(r^2(p-t)^2\), yielding \(m\le(1+rp)\rho(r)\).

## Checks against possible failure modes

**A factor lost at the long band.** For \(x\in[y,y+t]\), \(dy\le Z(x)\le n(y+t)\), and globally \(0\le Z(x)\le1+d(y+t)\). Thus \(d^2 y/n\le q\le n(y+t)+1/n\). The latter uses \(d+dn=n^2-1\). In the band, \(|Z-dy|\le dt+1\) because \(y+t\le1\). Elsewhere the bound \(d(Y+t)+1\) is needed only on the background contribution, of weight \(1/n\). Centering at \(dy\) bounds the true variance from above. This proves exactly the variance bound used by the script. The short second-moment bound follows from \(Z^2\le mLZ\).

**The sign of the quadratic coefficient.** Let \(A_1=1/24+m(1/6-p)\), \(A_2=1/720+m(1/120-p/6+h)\), where \(h\) is the short second moment. Let \(\beta=1/6+m/2\), \(\delta=1/120+(m/2)(1/12-p)\), and let \(v\) be the long second moment. The first and second Taylor coefficients of the full mean are
\[
 A_1+(n/2)(\beta-q),\qquad A_2+(n/2)(\delta-\beta q+v).
\]
Vanishing of the first replaces the second by \(A_2+qA_1+(n/2)(\delta+v-q^2)\). The cross term is **positive**. Lean even replaces \(A_1\) by the upper bound \(1/24+m/6\) in the stationarity test and curvature bound. Strict negativity survives this relaxation. As a scale check, the relaxed upper bound is approximately \(-2.95\cdot10^{224}\). The kernel comparisons use no floating point.

**Initial comparison and escape.** At \(y=0\), the certified \(q p < m/(2\cdot12)\) and \(p>1/12\) imply \(q<m/2\). Consequently \(q(1+rp)\le(m/2)W\), and Jensen gives \(q\le WU/2\). The long contribution is at least \(n/2\). Likewise \(SU\ge m\) from \(p<1/6\), so the path forces strict inequality for every positive rate. The lower bound \(M\ge P\ge1/2+r/24\) works uniformly in band position beyond the cutoff \(24M(0)\).

**Continuity and the first transition.** Work with \(D(y,r)=(M(y,r)-M(y,0))/r\), continued to the rate derivative at zero. On the compact rate interval take the supremum of positions where the whole fiber is strictly positive. There is no need to assume this set is connected. A negative value at the supremum contradicts local stability. A strictly positive fiber there would allow extension to its right by the tube lemma. The terminal position has negative initial derivative, so the supremum lies strictly before it. At the contact position, \(D(y,0)=0\) would imply \(\partial_rD(y,0)<0\) by the curvature bound and hence a negative value for small positive rates. Thus \(D(y,0)>0\), and the contact is at a positive rate. This argument avoids choosing a continuous minimizing branch. The Lean proof finds a transition and does not claim it is the earliest one.

**Sharpness beyond the finite check.** I found no flaw in the separate singular limit in `threshold-research.md`. The fixed example by itself only rules out a universal uniqueness guarantee at this particular product or above. Approaching the threshold arbitrarily closely requires the separate family. There the strict interval for \(p_*\) exists because the two margins are \(bc/3\) and \(b^2/3\). The long-band error in the mean of the minimum kernel is \(O(n_0t+1)=o(m)\). The normalized long gap has \(y\to0\) and \(yN^4\to\infty\), while the band has optical thickness \(N\sqrt r\). These justify the positive-compact limiting response including rate derivatives. The small-rate Jensen bound has a uniform strict margin because \(\theta_+<1\). The positive-rate limiting well is nondegenerate by strict increase of \(W_0^2G'\), and the high-rate tail grows uniformly. These arguments require the indicated positive fixed other-arm length and \(0<b<1\). They remain analytic arguments outside this finite Lean certificate.
