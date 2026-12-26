# What Lean verifies

The restart development uses Lean 4.28.0 and its standard library. The main statements are [FirstStep.globalBound](Global.lean) and [Upper.serialSharp](Main.lean). Each is checked for every finite order, not just the numerical test cases. The proofs work over linearly ordered fields. For existence of an optimum the field must have the least-upper-bound property on the unit interval. This is a property of the real numbers.

## Reproduction

From the archive root run `python verify.py` with Lean 4.28.0 on PATH, Python 3.10 or newer and SymPy (tested on 1.14.0). The runner copies only Lean source into a new temporary directory, compiles dependencies in order, and prints the axiom reports. To select a particular binary use an absolute path in the LEAN environment variable. No mathlib or network access is needed. [Recorded output](../checks.txt) includes the compiler version. The two main declarations depend only on propext, Classical.choice and Quot.sound.

## Upper bound

For N distinct transient states, put H = −Q and let p denote the starting distribution. For the first-step system

    (rI + H)x = (1 + r M)1,     M = p x,

the theorem takes solutions near (0,0), a positive rate witnessing nonconstancy at t=0, and nonzero determinants at the origin and the witness. The input includes a signed permutation list with the usual exchange symmetry. The matrix entries and starting probabilities have bounded first difference quotients in t. This permits continuously differentiable input after local rescaling. See the [assumptions](first-step-scope.md).

The output is a uniform inequality. There are δ,K > 0 such that whenever 0 ≤ t < δ and 0 < r < δ, a local minimum forces N ≥ 3 and r^(N−2) ≤ Kt. No branch of optimizers or differentiability of such a branch is assumed.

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

This is a proof in the finite first-step formulation. The stochastic interpretation of the equations from exponential holding times, the fact that finite transience supplies finite expected times and nonsingular resolvents, and the construction of the ordinary signed permutation enumeration are outside Lean. No probability space or sample paths are constructed. The paper states these links. The broader interpolation theorem, alternate realizations, delay theorem and counterexample are separate paper arguments. No claim of priority follows from formal verification.
