# From local Taylor data to the conditional count

`DiskProof.full` in DiskFull.lean proves the bound
\[
 n^4\le 10^{15} A^{12} K D^2
\]
over an ordered field satisfying the least upper bound property on the unit interval. Here \(K,D\ge1\), \(A\ge12800\) and \(n\) counts any finite ordered selection of positive stationary rates with multiplicities. The constants are loose. The proof uses Lean 4.28 and Std.

The earlier count assumed either two products over the selected zeros or a pole-cleared count. The new endpoint derives both alternatives, including the complex zero-counting estimates, from scalar Taylor, growth and real-axis comparison data. It uses neither complex integration nor a logarithm. The Jensen result is the product inequality needed for this application. The proof does not establish the general Jensen integral formula.

## Analytic argument checked by Lean

1. DiskCompact through DiskMax prove the maximum principle. Compactness for directed local covers of a rectangle follows from completeness in one dimension applied twice. The squared modulus \(f\) has axis Taylor jets satisfying \(f\Delta f=|\nabla f|^2\), including at a zero. The identity is preserved by products and by reciprocals where positive. A positive interior maximum of \(f+\epsilon |z-Z|^2\) would contradict the second difference inequalities. DiskRing allows the jet condition to hold only where a function exceeds the proposed bound.
2. DiskFactors through DiskModel handle repeated real zeros. DiskSeries uses finite continuous complex remainders satisfying \(R_j(z)=R_j(c)+(z-c)R_{j+1}(z)\). Three additional orders supply the local axis expansions. DiskGlue proves uniqueness and compatibility of continuous local quotients by testing off the real axis. Division by the nonvanishing factors is proved with reciprocal Taylor jets. On the boundary the squared numerator and denominator products are identical. Evaluating the maximum principle at an interior point gives the squared Blaschke product. DiskBlaschke also handles division by \((1+z)^k\).
3. DiskOrder through DiskAnalytic derive the complex zero orders. The real derivative ladder and repeated Rolle arguments give a one-sided power bound at every repeated root. The change of coordinate \(z=\sqrt{Kr}\) preserves that bound. A local comparison of the squared modulus on the real line with a constant times the squared real function transfers the order to the complex Taylor coefficients. No complex vanishing coefficients or lists of complex zeros need to be supplied to `full`.
4. DiskReflect through DiskCauchy prove the first derivative Cauchy inequality in squared moduli. Apply the maximum principle to the squared modulus of \((f(z)-f(-z))/z\), extending it through the center by the first Taylor remainder. DiskCauchyHigh uses translated charts of radius \(x/4\) for \(x=\Re z>0\). With the path majorant and normalization at the center, it obtains \(x^{12}F(z)\le2^{184} Z^{12}F(Z)\) for the squared modulus \(F=|H|^2\).
5. DiskClip through DiskJensen use a tangent disk of radius \(Z\) and center \(Z\). The weighted squared modulus \(T(z)=|z|^{26}F(z)\) satisfies \(T(z)\le 2^{13} C Z^{25} F(Z)x\) there, by \(|z|^2\le2Zx\). Clipping at this linear bound gives a continuous extension through zero. Its boundary maximum is at most \(2^{14} C T(Z)\). Evaluating the product estimate at the center gives the Jensen budget, with exponent 200 sufficient.
6. DiskRing, DiskHole and DiskAnchor replace the small-arc argument by an annulus comparison. For \(0<t\le Z/4\), take the disk Blaschke factor \(B_t\) vanishing at \(t\). In the ratio \(T/|B_t|^{2N}\), floor the squared numerator of the factor at its value for \(|z-t|=t/4\). Outside that inner disk the ratio has the required jets. Inside, the multiplier is at most \(128^N\). Choose \((2p+1)Z<Nt\le(2p+2)Z\) where \(2^p\) pays for the outer boundary. The center multiplier exceeds \(2^p\), so there exists a point in the inner disk where \(128^N T(z)>T(Z)\). This is the needed lower anchor. It uses no hypotheses on the location or number of zeros in the hole.
7. DiskLowerQ and DiskUpperQ use pole distances, the comparison of clearing factors with their reference sizes, and local Cauchy charts of \(Q\) and \(QM\) to bound the squared modulus \(G=|Q^2H|^2\). DiskSmall uses the disk of radius \(8t\) centered at zero. Every zero in \([0,t]\) costs a factor of at least two in the squared product at the inner anchor. DiskGap combines the two counts, and DiskPartition constructs the actual sublists. DiskBand handles both the direct and Rolle-shifted alternatives. DiskFull then invokes the existing scale, moment, mesh and count proofs.

## Hypotheses that remain

The coordinates above are scaled, with \(Z^2=K r_*\) at the original cutoff \(r_*\), and the complex mean is evaluated at \(z^2/K\). In `Input`, \(F\) represents \(|r_*M'(z^2/K)/M(r_*)|^2\). The real part and imaginary part are separate ordered-field coordinates. A chart supplies the ordinary Taylor remainder identities, continuity, derivative normalization and relevant bounds on the chart boundary. The code proves consequences of these data. It does not construct the functions from a diffusion, formalize a general complex analysis library, or prove the ODE, stochastic and spectral representations.

* The high-rate inputs are still `High.Spectrum`, `High.Transfer`, compatibility of the real derivative ladder and the complex normalization, and `Outer`. In particular the path majorant for the translated mean charts has the size from HighH. Its use in the charts and the chain-rule identity must be supplied.
* In the gap branch the hypotheses include the mesh and spectral data of CountCell, `Inner` with its local Taylor and clearing charts, the Wronskian triangle estimate, the pole factors and the edge bounds for the undifferentiated cleared mean and polynomial. The bounds have the sizes from HighDisk and HighPole. Their identification with these charts remains external.
* In the slow branch the hypotheses include Count.SmallRates and a polynomial growth bound with one nonzero near-threshold witness and its dyadic cost. The survival, low moment, shifted-function and side-pole arguments are still needed to construct those data. The auxiliary function may differ from the shifted real derivative by a locally bounded factor.
* `Traced` requests local Taylor expansions through order \(n+3\) and a local one-sided real-axis comparison. It suffices to give the corresponding modulus identity up to a locally bounded multiplier. The input must be established uniformly over the chosen root lists and parameters to recover the full manuscript theorem.

## Build

Build CountUpper and the High modules first, following their notes. From this directory run

~~~sh
export LEAN_PATH=.:../../restart
for m in DiskCompact DiskTaylor DiskCont DiskJet DiskExtreme DiskMax DiskFactors DiskProduct DiskGlue DiskInv DiskDivide DiskLocal DiskSeries DiskHol DiskReflect DiskOdd DiskClip DiskModel DiskTangent DiskJensen DiskPower DiskHole DiskCauchy DiskCauchyHigh DiskUpperQ DiskRing DiskAnchor DiskSmall DiskLink DiskLowerQ DiskOrder DiskTrace DiskRepeat DiskZero DiskBlaschke DiskBand DiskAnalytic DiskGap DiskUpper DiskInputs DiskPartition DiskFull
do
  lean -j 1 -o "$m.olean" "$m.lean" || exit 1
done
~~~
