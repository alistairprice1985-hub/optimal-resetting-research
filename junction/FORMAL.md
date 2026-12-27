# What Lean verifies for the Y-shaped diffusion

AI utilising a research process developed by Alistair David Bates Price.

For the expanded proof see the [current guide](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/lean-y-tree/junction/formal/ORDER.md). The notes below describe the earlier proof on main.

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
This specifies the action of the generator, including resets to one fixed point. The tests respect both joins and both reflecting ends. [Expected](formal/RegOccDomain.lean) uses only \(p\), as the least upper bound of finite lower sums over all finite time intervals. Applying the identity to \(H\) gives \(t p(t)\le\int_0^t p(s)\,ds\le B\) and an error at most \(2Bp(t)\) from \(M\). [RegOccLimit](formal/RegOccLimit.lean) and [RegOccExpected](formal/RegOccExpected.lean) prove the passage to the full mean. This is a proof for every law satisfying the weak generator specification. It does not construct Brownian motion, a Poisson process or a probability space. Existence of the ordinary reset diffusion and its stopped Dynkin formula use standard probability theory outside this Lean development.

## Proof map

1. [Volterra integration](formal/vol.md) constructs spatial integrals from lower sums and the path solutions from the differential equations. [Taylor estimates](formal/taylor.md) identify their rate derivatives and coefficient inequalities.
2. [Reflecting segments](formal/physical.md) use the same spatial integration, variation of parameters and a positive quadratic form. They give the arm response, its derivatives, and both geometric integral inequalities without a spectral theorem.
3. [TreeTheorem](formal/TreeTheorem.lean) combines the four edges. [AngleTree and AngleAdaptive](formal/angle.md) give the split-dependent cutoff and a stronger version using the actual path. [OccCutoff](formal/OccCutoff.lean) then connects the spatial mean to survival integrals.
4. An independent [mixture proof](formal/mix.md) derives the same arm inequalities for countably many spectral masses. [Coexistence](formal/coexist.md) and [its Green equation refinement](formal/cr.md) concern the opposite direction. The [finite certificate](formal/band.md) in [BandSpatial](formal/BandSpatial.lean) discharges the additional spatial hypotheses for the example within $10^{-12}$ of the cutoff.

## Sharpness in both orientations

[Short.RI.sharp](formal/RegSharp.lean) proves the matching converse at every fixed interior split $b+c=1$. Fix a product $s^2>4(b^2+c^2)/9$. For every sufficiently large contrast $H$ and $H L^2=s^2$, there are examples with reflecting lengths $(L,1)$ and $(1,L)$. The path density is one. Each reflecting segment carries just one high-density interval, with background density one. In the conclusion [Two](formal/RegTwo.lean) there is a positive right derivative at zero, the value at zero is globally minimal, and a second global optimum occurs at a positive rate. Additional ties are allowed. The least split-dependent constant is $2/9$ at $b=c=1/2$.

[Applications.lean](../real/Applications.lean) specializes sharpness, the piecewise theorem and the regulated cutoff to the real numbers using Mathlib. It uses the least-upper-bound theorem in [Realize.lean](../real/Realize.lean).

## Separate work on counting minima

The threshold and its sharpness are both covered. This snapshot has partial proofs for the general order of growth, the first finite-contrast correction and other refinements. The inverse construction for arbitrary numbers of minima, one-band reduction and barrier counts use written arguments. Some of their ingredients are checked individually.

* [Low rates](formal/low.md) and [high rates](formal/high-notes.md) give estimates from specified transfer and moment data.
* [Zero counts](formal/count-notes.md) and [complex estimates](formal/disk-notes.md) give conditional bounds on numbers of zeros, including a maximum principle and product estimates.
* [Cauchy permanents](formal/cauchy.md) concern cancellation of unwanted residues for unequal lengths.

## Reproduction

From the source archive root run `python verify.py` with Lean 4.28.0 on PATH, Python 3.10 or newer, SymPy and mpmath. The default proof project uses only Lean and Std. Each proof module is compiled from source in a fresh directory. See [the compiler output](../checks.txt) for source digest and printed axiom reports. Standard reports for the principal endpoints contain only propositional extensionality, classical choice and quotient soundness.
