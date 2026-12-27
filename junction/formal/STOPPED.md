# Existence of weak stopped dynamics

[RealRestart.stopped](../../real/StoppedReal.lean) and [Stopped.realized](StoppedMain.lean) give a family of weak stopped laws for **every** allowed medium. For each nonnegative reset rate the mean absorption time, defined as the supremum of all finite lower sums of survival, is finite and equals the physical mean used in the optimization theorems. Every law satisfying the weak equations gives this same mean. No compatibility between choices at different rates is needed.

## Scope

The graph has a unit start-to-target path. The start lies at distance b from a junction, with distance c from there to the absorbing target. The two reflecting lengths d and e and the bridge length b may vanish. The geometry requires c > 0. Each density lies in [1,K] and satisfies the regulated-function hypothesis of [Arbor.Medium](ArborSolution.lean). Coefficients may jump. Each edge is parameterized by physical length. The generator convention is

    LᵣF = F″/w + r(F(start) − F).

The domain uses primitives and permits the second spatial derivative to be defined through integration. At a junction one imposes continuity and vanishing total outward derivative. At a reflector one imposes zero derivative. The expectations exclude the absorbed mass. For a test F with generator G the law is

    PₜF + (1 − Pₜ1)F(target) − F(start) = ∫₀ᵗ PₛG ds.

[Domain](RegOccTest.lean) and [Law](RegOccDomain.lean) contain the exact assumptions. [PositiveLaw](StoppedPositive.lean) adds positivity, initial evaluation and linearity on all regulated observables, including ones with different edge traces. The implementation extends evaluation by zero outside that linear space. All observables in the displayed identity belong to it. The theorem is an existence and identification statement for one-time expectation functionals. It does not construct a probability space of paths or assert uniqueness of the whole transition law.

## Argument

1. Orient the edges from the target toward the reflecting leaves. For h > 0 with hr ≤ 1, put s = 1/h. One step V from input U solves

       (s − L₀)V = (s − r)U + rU(start),     V(target) = 0.

   [Arbor.Network.solve](ArborNetwork.lean) constructs the solution with the matching and reflecting conditions. The tree maximum principle gives positivity and contraction. See [StoppedLinear](StoppedLinear.lean), [StoppedContraction](StoppedContraction.lean) and [StoppedDominated](StoppedDominated.lean). Iterating the unit input gives a decreasing survival sequence S. Evaluation of any input bounded by B is bounded in absolute value by B S.
2. Write Mᵢ for the ith iterate of F − F(target) evaluated at the start. Write Nᵢ for the corresponding value for G. If |G| ≤ B, the step equation gives

       |Mᵢ₊₁ − Mᵢ − hNᵢ₊₁| ≤ 2rB h².

   [StoppedImpulse](StoppedImpulse.lean) proves this by subtracting two resolvent equations and propagating the one-step bound. [StoppedBoundary](StoppedBoundary.lean) verifies all reversals and derivative signs.
3. The generator image G may be nonzero at the target. Approximate G − G(target) uniformly on each segment by a polynomial with the same endpoint values and flat tangents there. [SpreadApprox](SpreadApprox.lean) constructs the approximation, including zero lengths. Its second derivative is bounded. The tree maximum principle in [StoppedGuard](StoppedGuard.lean) now bounds its change in one step by C h. For any ε > 0 there is a finite C, independent of h, such that for i ≤ j

       |Nⱼ − Nᵢ| ≤ ε + C(j − i)h + B(Sᵢ − Sⱼ).

   This last term accounts for absorption without assuming survival is continuous. See [StoppedExcursion](StoppedExcursion.lean).
4. Use a common ultrafilter at h → 0⁺ to take limits of the iterates at floor(t/h) for all t and inputs. [StoppedTower](StoppedTower.lean), [StoppedFilter](StoppedFilter.lean) and [StoppedChoice](StoppedChoice.lean) supply the existence argument in Lean's standard library. [StoppedBlocks](StoppedBlocks.lean) sums the step bounds. [StoppedStage](StoppedStage.lean) passes to the limit and [StoppedIntegral](StoppedIntegral.lean) proves the integral identity by finite lower sums. The terms involving survival telescope to a quantity bounded by the mesh times a fixed constant.
5. [StoppedLaw](StoppedLaw.lean) recovers the weak law. [StoppedFunctional](StoppedFunctional.lean) proves positivity and linearity. [RegOccExpected](RegOccExpected.lean) identifies the mean via the spatial solution, and [JunctionLinkZero](JunctionLinkZero.lean) supplies the formula at zero rate. [StoppedMain](StoppedMain.lean) combines these with the quantitative optimization results.

