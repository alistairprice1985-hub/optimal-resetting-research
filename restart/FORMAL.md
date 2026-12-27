# What Lean verifies

The [paper](physics.pdf) studies continuous-time Markov chains with an independent reset clock and a fresh draw from the starting law on every reset. Lean 4.28.0 and Std verify the **sharp exponents and explicit finite-state examples for arbitrary state count**, including an event-based definition of elapsed time. They also verify the state-count bounds on stationary rates and local minima and the minimal sizes for prescribed global minima in both models.

| Result | Upper bound | Attainment |
|---|---|---|
| Instantaneous onset | [Restart.instantaneous](Onset.lean) | [Restart.sharpInstant](OnsetSharp.lean) |
| Onset with positive mean delay | [Restart.delayed](Onset.lean) | [Restart.sharpPaid](OnsetSharp.lean) |
| Instantaneous critical points and local minima | [FiniteChain.critical](ChainDerivative.lean) and [localMinima](ChainExtrema.lean) | [SerialGraph.prescribedLocal](SerialGraphLocal.lean) for minima |
| Positive delay | [delayedCritical and delayedLocalMinima](DelayExtrema.lean) | [PaidKnots.exact](PaidKnotsSharp.lean) for minima |
| Prescribed global minima with optional zero | [FiniteChain.minimumSize](FiniteChain.lean) and [PaidKnots.count](PaidKnotsSharp.lean) | [serial laws](SerialGraphKnots.lean) and [delayed laws](paid-knots.md) |

For \(k\) distinct positive minima and an endpoint indicator \(z\), the sharp state counts are \(2k+z+1\) for a nonconstant immediate objective and \(2k+z\) for a positive delay. The law varies across lists of rates, and in the delayed construction the mean charge may also vary. The generator is fixed in advance for a given size.

For one explicit fully connected generator in each size, [Fixed.all](FixedStationary.lean) realizes arbitrary stationary lists up to the sharp instantaneous bound, prescribed immediate optima at a common level, and delayed optima for all sufficiently small positive overheads. Only the strictly positive starting law has to change. See the [precise quantifiers and limits](Fixed-scope.md) and [construction](Fixed-construction.md).

## What defines the expectation

[Elapsed.lean](Elapsed.lean) specifies the objective by a limit of costs for at most \(n\) events. The inputs are the generator, starting law, mean delay and rate. The definition uses survival functions, the two competing clocks' probability integrals and finite draws. It does not mention a determinant, a renewal formula or an assumed solution of linear equations. [Restart.elapsed_iff](Elapsed.lean) gives existence, uniqueness and the rational value of that limit. The proofs [fromClocks](EventPaidModel.lean) and [graphIff](TransientGraph.lean) supply the waiting-time and transience steps. See [the event and serial model](serial-bridge.md).

The algebra is over a linearly ordered field. Limits and existence of extrema use the least upper bound property on the unit interval, named Upper.CompleteUnit. The assumed property applies to the real numbers.

## Reproduction

From the archive root run `python verify.py` with Lean 4.28.0 on PATH, Python 3.10 or newer and SymPy (tested on 1.14.0). The runner copies only Lean source into a new temporary directory, compiles dependencies in order, and prints the axiom reports. To select a particular binary use an absolute path in the LEAN environment variable. No mathlib or network access is needed. [Recorded output](../checks.txt) includes the compiler version. The axiom reports for the endpoints above contain only propext, Classical.choice and Quot.sound.

## Upper bound

Use a list of \(N\) distinct transient states, \(H=-Q\) and a normalized law \(p\). Admissibility asks for nonpositive off-diagonal entries of \(H\), nonnegative row sums, nonnegative starting probabilities and an escape edge or positive killing in each nonempty subset. The entries have bounded first difference quotients in the control \(t\), a condition satisfied locally by continuously differentiable data. The immediate case also assumes a positive rate at which the mean at the critical parameter differs from that at zero. The positive-delay case uses a positive mean delay at criticality. No differentiability of the minimizing branch is assumed.

[Permutations](Permutations.lean), [Elimination](Elimination.lean) and [FiniteChain](FiniteChain.lean) construct the determinant and prove nonsingularity and the unique first-step mean. See the [lower-level interface](first-step-scope.md).

The output is a uniform inequality. There are δ,K > 0 such that whenever 0 ≤ t < δ and 0 < r < δ, a local minimum forces N ≥ 3 and r^(N−2) ≤ Kt. With a positive delay the conclusions become N ≥ 2 and r^(N−1) ≤ Kt.

* [Degree](Degree.lean) bounds degrees in the finite signed sums. [FirstStep](FirstStep.lean) uses cancellation under column swaps to derive the quotient. [Chain](Chain.lean) justifies local comparison of ratios.
* [Upper](Upper.lean) proves stationarity by direct polynomial expansion. [Contact](Contact.lean) and [Factor](Factor.lean) isolate the first nonzero term and the bounded perturbation. [Bounds](Bounds.lean) proves the uniform inequality. [Global](Global.lean) allows any nonsingular witness of nonconstancy at a positive rate.

## Attainment

Write N = m+3 and n = m+1. There is a fixed positive rate a and one pair of endpoint distributions. Their affine interpolation gives a positive normalized law for every −1 ≤ t ≤ 1. The serial chain has one rate-a stage and N−1 rate-two stages. The objective is the unique solution to its first-step recursion, including at zero, where its mean is one.

For t ≤ 0 the unique optimum is zero. For 0 < t < 1/2 there exists a global optimum. For every tolerance u > 0, all sufficiently small positive t and **every** global minimizer r satisfy

    0 < r < u,      |(n+1)r^n − t| ≤ u t.

Over the reals this is the power form of r ∼ (t/(n+1))^(1/n). The theorem uses the power form to avoid a choice of real-root notation.

* [Mixture](Mixture.lean), [Transform](Transform.lean) and [Affine](Affine.lean) construct the weights, compute the transform and fix the endpoint lists before t varies.
* [Serial](Serial.lean) and [SerialAffine](SerialAffine.lean) use synthetic division to obtain a common polynomial denominator. [Mean](Mean.lean) evaluates the zero-rate duration from the weights.
* [Compact](Compact.lean) derives minimum attainment from the least-upper-bound property. [Sharp](Sharp.lean) localizes global minimizers. [Bridge](Bridge.lean) derives the stationary equation, controls the logarithmic derivative and obtains the uniform error estimate.
* [Attainment](Attainment.lean), [Renewal](Renewal.lean) and [Main](Main.lean) combine the arguments and prove uniqueness of the expected time from the serial first-step recursion.

## Boundary

The formal model works with clock laws, probabilities of independent events, finite sums and limits of their expectations. There is no construction of a continuous-time probability space or sample paths. The delay law in this interpretation has finite support, including all deterministic delays. The analytical argument uses only its finite mean. The refinements to reduced survival degree, the inverse problem on an arbitrary irreducible generator, alternate deterministic-start examples and the claims about continuum diffusion are separate paper results. Formal checking cannot establish historical priority.
