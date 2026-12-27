# What Lean verifies for the Y-shaped diffusion

AI utilising a research process developed by Alistair David Bates Price. Research draft, 27 December 2026.

Read the [paper](junction.pdf) for the model. The main entry points are in the namespace `RealRestart.Launch`. The [construction guide](formal/ORDER.md) explains the movable-junction mechanism. The [priority assessment](../literature/fixed-claims.md) is separate. Formal verification cannot adjudicate originality.

## The measured quantity

[LaunchReported](../real/LaunchReported.lean) defines `reported` by integrating the first time a path visits the target. It uses a common stream of independent no-reset paths and independent exponential thresholds. At positive rates a trial is interrupted at its threshold divided by the rate. Zero ignores the clock. This quantity is a population expectation.

* [SemigroupCommonReal](../real/SemigroupCommonReal.lean) and `existsRuns` construct an experiment for every medium. [The process guide](formal/PROCESS.md) traces the integrated edge equation through transition kernels, path regularity, stopping times and independent trials. Almost-sure properties of paths apply at each fixed rate. The joint construction in the rate parameter is at the launch point.
* `identify` needs the generator law and an absorbed realization. It uses uniqueness of the one-time laws together with the target visit sets to prove integrability and identify the mean. One-time marginals alone would not suffice. The transfer formula is a conclusion.
* `Runs.eq` gives equality on the nonnegative half-line. [LaunchRates](../real/LaunchRates.lean) and [LaunchComparisons](../real/LaunchComparisons.lean) show that the counts respect this equality. Derivatives are transferred at strictly positive rates. Local minimality at zero is one-sided. [PhysicalTable](../real/PhysicalTable.lean) relates repeated stationary entries to successive vanishing derivatives.

## Statements to inspect

Write $L=\min(L_1,L_2)$ and $U=\max(L_1,L_2)$. The path of length one has a junction at distance $b$ from the launch point and $c=1-b$ from the target. Take $K\ge1$ and both caps positive. The upper class allows regulated densities between one and $K$ on each edge. A `Largest` value is an attained integer maximum over the indicated media. Different counts can have different maximizing examples.

Put $a=\log(1+\min(K,L))$, $\Phi=1+(K a^2)^{1/4}$, $\Psi=1+[K\min(a^2,LU^2)]^{1/4}$ and $X=1+[K\min(a^2,LU^2/(bc))]^{1/4}$. For fixed $0<b<1$, $X$ and $\Psi$ are comparable. The following give orders. See the Lean statements for the explicit constants.

| Entry point | What the theorem asserts |
|---|---|
| [free](../real/LaunchLaw.lean) | Allowing the position to vary, the largest global count, largest local count and one plus the largest positive stationary count with multiplicity have order $\Phi$. |
| [fixed](../real/LaunchLaw.lean) | At a prescribed interior position the global count has order $\Psi$, while the local count and one plus the stationary count have order $\Phi$. |
| [nearStart](../real/LaunchLaw.lean) | For $L\le b\le1/2$ the fourth power of the largest global count is within absolute factors of $1+K\min(L^2,LU^2/b)$. |
| [beneficial](../real/LaunchBeneficial.lean) | One plus the largest number of strict minima beating zero has order $\Psi$. The same holds for one plus the largest count of all stationary orders at or after a positive rate performing at least as well as zero. Both have the refinement in `nearStart`. |
| [laterHeight](../real/LaunchHeight.lean) | For positive lengths $d,e\le1$ and $H\ge M(0)-P(0)$, assume $r>0$, $M'(r)\le0$ and $M(r)\le P(0)+H$. A stationary list at or after $r$ has $bc n^4\le10^{40}(bc+Hde)$. Here $P(0)$ is the bare path contribution. |
| [regularCurve](../real/LaunchLocalCurve.lean) | Put $L=U=K^{-1/3}$. For $K(bc)^{12}>10^{630}$ a smooth example has at least $[K(bc)^6/10^{414}]^{1/12}$ distinct nondegenerate strict local minima at one height above the unique global minimum at zero. The global count remains bounded over the whole capped class. |
| [freeSmall and freeLarge](../real/LaunchLaw.lean) | Count a selected ordered list of global minimizers with a separating value at least $q$ times their common height in every gap. For $1<q\le2$ the order is $h_D(\Phi)$. For $q\ge2$ Lean uses $1+\log(1+K\min(1,L)^2)/\log q$. |
| [fixedSmall and fixedLarge](../real/LaunchLaw.lean) | At fixed position the orders are $h_D(X)$ and $1+\log(X)/\log q$. The lower weights are $w^{64}$ and $w$ respectively, with $w=c$ for $L\le b$ and $w=bc$ otherwise. Upper constants are absolute. |

Here $D=1+\log(1/(q-1))$ for $q\le2$ and $h_D(x)=\min(x,D[1+\log^+(x/D)])$. Zero may be selected if it is globally optimal. A separating value exactly at the threshold qualifies in the upper class. The lower construction gives strict separation. [PositionResolution](../real/PositionResolution.lean) gives the stronger comparison across admissible classes. These statements include exact lengths or caps. Equality of orders need not imply equality of the exact counts.

### Two ways to count useful rates

[Winners](../real/TailWinners.lean) requires a list without repeats. [TailRates](../real/TailJoint.lean) allows repeated entries up to their orders as zeros of the derivative. An entry $r_i$ requires a witness $0<h\le r_i$ with $M(h)\le M(0)$. For a nonempty list a witness for the smallest entry suffices for all. Subsequent values may exceed the no-reset mean. Choosing $h=0$ would give a false bound. [TailBalanced](formal/TailBalanced.lean) uses the initial rise. [TailPair](formal/TailPair.lean) bounds the count after a quantitative decrease. [HeightMass](formal/HeightMass.lean) and [HeightIdentify](formal/HeightIdentify.lean) treat a bounded-height nonascending point.

### Separate intervals meeting a target

For each absolute time threshold $H$, count components of $\{r>0:M(r)<H\}$. [LaunchWindows](../real/LaunchWindows.lean) gives an upper bound for any $H\le M(0)$. The proof finds a stationary point in each gap between successive components, even if their only separator is one point at equality. [LaunchRangeDesign](../real/LaunchRangeDesign.lean) constructs a single smooth example with many distinct components for every $H$ in an interval strictly below $M(0)$. The interval depends on the example.

[LaunchComponents](../real/LaunchComponents.lean) proves the equivalence with choosing ordered representatives of pairwise distinct topological connected components. Its theorem `largestRanges` gives order $\Psi$ for one plus the maximum number of components over media and $H\le M(0)$, with fixed lengths or with caps. For $H\le0$ the set is empty. The sharper theorem prescribing $A=H/M(0)$ **before** choosing the example uses a separate written construction, even for $A=1$.

### Prescribing rates and contact orders

[prescribeOrder](../real/LaunchMultiplicity.lean) for a movable junction and [allFixedOrders](../real/LaunchBudget.lean) for a prescribed junction give a capacity, then allow every positive list size up to that capacity. The sufficient thresholds are $\Phi\ge10^{41}$ and $(bc)^3\Psi>10^{54}$. The capacities are at least $\Phi/10^{23}$ and $(bc)^3\Psi/10^{54}$ respectively. The large constants are conservative.

For each list size an open interval and the optimal level are fixed before the nodes. Any list in that interval is allowed. Its distinct entries form the entire set of global optimizers. An entry repeated $j$ times has zero derivatives of orders 1 through $2j-1$ and a strictly positive derivative of order $2j$. The proof uses two-sided product bounds and Taylor's theorem. The smooth realization has density one in a neighborhood of each attachment. Alternatively, for each prescribed finite $N$ the reflecting densities can be polynomials of the form $1+x^{N+1}p(x)$. These are separate witnesses. [fixedPrescription](../real/LaunchExact.lean) keeps one interval across smaller cardinalities when only the optimizer set is specified.

### Limits of the formal claim

The central counts concern expected first visits. The broader sufficient criterion for prescribed nodes of unrestricted relative spread, the one-band reduction, the full variation estimate, the scalar spectral comparison and the dependence on a preassigned relative threshold in the component count are written arguments. Counting minima below a threshold does not by itself count separate components. The [finite example](local-finite.md) and the [two improvement intervals](windows.tex) have separate interval-arithmetic certificates.

## A theorem from the spatial model

The endpoint [Short.RI.Occ.cutoff](formal/RegOccCutoff.lean) works for regulated densities. [Short.Phys.Occ.cutoff](formal/OccCutoff.lean) gives a second proof for a differentiable subclass. Fix a unit start-to-target path split into lengths \(b\ge0\) and \(c>0\) with \(b+c=1\). Attach reflecting segments of lengths \(L_1,L_2>0\) behind the start and at the junction. Use a regulated speed density on the path and on each segment, with all densities at least one. Let \(K_i\) be any upper bound on the density of reflecting segment \(i\).

If **either** \(9 K_i L_i^2\le4(b^2+c^2)\), the following conclusions hold.

* The spatial mean exists and is unique at every rate on the closed half-line. One function and its first two derivatives describe all rates, including the right derivatives at zero.
* This mean attains its global minimum. Exactly one point is a local minimum, with zero tested one-sidedly. There is at most one stationary rate. The second derivative is positive at any such rate.
* For any law with the specified stopped generator, the mean given by the survival integral exists, is finite and equals the spatial mean.

[Short.Phys.Occ.unique](formal/OccCutoff.lean) gives the corresponding statement directly for a family of survival integrals under the split-independent hypothesis \(K_i L_i^2\le2/9\). Equality is included. Neither endpoint assumes a transfer formula, a spectral expansion, regularity in reset rate or an optimum. The upper density bound is needed only for the selected reflecting segment. The other segment's finite upper bound also follows from its regularity on a compact interval.

## Meaning and scope

The algebra is over a linearly ordered field with a least upper bound property on the unit interval, called [CompleteUnit](../restart/Compact.lean). For the application take the real field. [Regular](formal/VolPrimitive.lean) means that a function has a first derivative with locally bounded quadratic Taylor remainder, on the nonnegative axis using extensions. This covers smooth speeds, including constant speeds. The general statement uses [Density](formal/RegLinear.lean). [Short.RI.piecewise](formal/RegSided.lean) includes bounded speeds with one-sided limits. Jump discontinuities are allowed. The [proof guide](formal/physical.md) describes the integrated spatial equations.

[Mean](formal/RegTree.lean) is the spatial boundary equation. With \(U\) the expected remaining time and \(M\) its value at the start, \(H=M-U\) solves \(H''=w(1+rH)\) on each edge. Its starting value is zero, its target value is \(M\). The definition imposes continuity, the two derivative balances and the two reflecting boundary conditions. It has no division by \(r\).

[Law](formal/RegOccDomain.lean) specifies one-time expectations of the stopped process. Write \(P_t F\) for the expectation of \(F\) on paths still unabsorbed at \(t\) and \(p(t)=P_t1\). The assumptions are a nonincreasing nonnegative survival function starting at one, the expectation bound \(|P_tF|\le Bp(t)\) for tests bounded by \(B\), and the stopped Dynkin identity for [generator tests](formal/RegOccTest.lean)
\[
 P_tF+(1-p(t))F(\mathrm{target})-F(\mathrm{start})
    =\int_0^t P_s G\,ds,\qquad G=F''/w+r(F(\mathrm{start})-F).
\]
This specifies the action of the generator, including resets to one fixed point. The tests respect both joins and both reflecting ends. [Expected](formal/RegOccDomain.lean) uses only \(p\), as the least upper bound of finite lower sums over all finite time intervals. Applying the identity to \(H\) gives \(t p(t)\le\int_0^t p(s)\,ds\le B\) and an error at most \(2Bp(t)\) from \(M\). [RegOccLimit](formal/RegOccLimit.lean) and [RegOccExpected](formal/RegOccExpected.lean) prove the passage to the full mean. This is a proof for every law satisfying the weak generator specification. The weak-law argument is conditional. The path construction and identification at the beginning of this guide establish the launch-point experiment separately.

## Proof map

1. [Volterra integration](formal/vol.md) constructs spatial integrals from lower sums and the path solutions from the differential equations. [Taylor estimates](formal/taylor.md) identify their rate derivatives and coefficient inequalities.
2. [Reflecting segments](formal/physical.md) use the same spatial integration, variation of parameters and a positive quadratic form. They give the arm response, its derivatives, and both geometric integral inequalities without a spectral theorem.
3. [TreeTheorem](formal/TreeTheorem.lean) combines the four edges. [AngleTree and AngleAdaptive](formal/angle.md) give the split-dependent cutoff and a stronger version using the actual path. [OccCutoff](formal/OccCutoff.lean) then connects the spatial mean to survival integrals.
4. An independent [mixture proof](formal/mix.md) derives the same arm inequalities for countably many spectral masses. [Coexistence](formal/coexist.md) and [its Green equation refinement](formal/cr.md) concern the opposite direction. The [finite certificate](formal/band.md) in [BandSpatial](formal/BandSpatial.lean) discharges the additional spatial hypotheses for the example within $10^{-12}$ of the cutoff.

## Sharpness in both orientations

[Short.RI.sharp](formal/RegSharp.lean) proves the matching converse at every fixed interior split $b+c=1$. Fix a product $s^2>4(b^2+c^2)/9$. For every sufficiently large contrast $H$ and $H L^2=s^2$, there are examples with reflecting lengths $(L,1)$ and $(1,L)$. The path density is one. Each reflecting segment carries just one high-density interval, with background density one. In the conclusion [Two](formal/RegTwo.lean) there is a positive right derivative at zero, the value at zero is globally minimal, and a second global optimum occurs at a positive rate. Additional ties are allowed. The least split-dependent constant is $2/9$ at $b=c=1/2$.

[Applications.lean](../real/Applications.lean) specializes sharpness, the piecewise theorem and the regulated cutoff to the real numbers using Mathlib. It uses the least-upper-bound theorem in [Realize.lean](../real/Realize.lean).

## Additional proof ingredients

* [Low rates](formal/low.md) and [high rates](formal/high-notes.md) give estimates from specified transfer and moment data.
* [Zero counts](formal/count-notes.md) and [complex estimates](formal/disk-notes.md) give conditional bounds on numbers of zeros, including a maximum principle and product estimates.
* [Cauchy permanents](formal/cauchy.md) concern cancellation of unwanted residues for unequal lengths.

## Reproduction

For the full proof including the stochastic experiment follow [the Mathlib instructions](../real/README.md). For the core alone, run `python verify.py` with Lean 4.28.0 on PATH, Python 3.10 or newer, SymPy and mpmath. The default proof project uses only Lean and Std. Each proof module is compiled from source in a fresh directory. See [the compiler output](../checks.txt) for source digest and printed axiom reports. Standard reports for the principal endpoints contain only propositional extensionality, classical choice and quotient soundness.
