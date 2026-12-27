# The fixed-generator construction

The main endpoint is `Fixed.all` in `FixedStationary.lean`, checked in Lean 4.28.0 using Std and the other modules in this directory. It works over a linearly ordered field with the least upper bound property `Upper.CompleteUnit`. No imported implicit function theorem, interpolation theorem, spectral facts or Perron theorem are used. The final `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.

For every integer $n\ge0$, one explicit negative generator on $n+2$ transient states realizes all three of the following statements by varying only the strictly positive initial and reset law. Every off-diagonal entry of the generator is positive, every state has positive killing, and the uniform law is a left eigenvector with decay rate one. The tolerance $A>0$ on the maximum entrywise distance from uniform is chosen **after** fixing the generator.

1. For every multiset of at most $n$ nonnegative rates and every nonzero sufficiently small signed $e$, there is a law with exactly the specified stationary rates, counting multiplicities. The radius for $e$ is uniform over all the lists. The common control is the slow-pole coefficient $1+e$. In particular both orientations are available. The endpoint derivative is one-sided. Interior derivatives use the two-sided epsilon-delta definition. The stronger compactified statement `Fixed.prescription` allows any $n$ points of $[1/2,1]$, including $1$ for infinity. The exact factorization proves orders via the explicit repeated factors and a strictly positive rational multiplier.
2. A single positive value works for every list of $k$ positive global minima with optional endpoint indicated by $z$, when $2k+z\le n+1$. The proof also allows repetitions and redundant zero entries in the list.
3. With charged restart, any such list with $2k+z\le n+2$ is attainable for every sufficiently small positive overhead. The permitted overhead depends on the list. The value may vary.

The last two statements use `Fixed.Reach`. For nonempty prescriptions the claimed value is a lower bound with equality precisely on the desired set, so it is the attained optimum. For an empty prescription the theorem just supplies a strict lower bound. `Fixed.delayed` uses `FiniteChain.withDelay` including at zero overhead. `Fixed.mean` is `FiniteChain.mean` and `Fixed.responseMean` identifies it by the actual first-step equation and `FiniteChain.Physical.uniqueMean`. This is a finite-chain algebraic verification, not a construction of the stochastic process in continuous time.

## Scope versus the papers

This verifies the uniform stationary interpolation principle for a **constructed fixed irreducible generator in every size**. The result does not quantify over all irreducible generators. The Lean proof does not assert continuity or uniqueness of the selecting law, linear dependence of its distance on the prescribed perturbation, absence of common factors in the entire survival fraction, or alternative fixation of the uninterrupted mean. The polynomial first-step identity and the condition $f(0)=e$ are formalized. Interpreting the latter as a residue uses the explicit rational expression in the accompanying notes. Delayed stationary lists, delay-only onset, and sharp overhead asymptotics are outside these new modules. Theorems on arbitrary generators in the manuscript still require their own arguments. See [Fixed-construction.md](Fixed-construction.md) for the mathematical method.

## Reproduce

Compile the preexisting imports first. The direct requirements from outside this group are `UniversalCore`, `CriticalDerivative`, `TransientExpectation`, `FiniteChain` and `DelayExtrema`. Then from this directory run the following with Lean 4.28.0 on PATH.

```sh
export LEAN_PATH=.
for f in FixedBound FixedComplete FixedDivide FixedIterate FixedLimit FixedUniform \
         FixedMatrix FixedResolvent FixedCoefficients FixedLaw FixedMean \
         FixedCritical FixedSites FixedLevel FixedPad FixedIVT FixedPaid \
         FixedDerivative FixedRates FixedStationary
do
  lean -j 2 -o "$f.olean" "$f.lean" || exit 1
done
```

## Proof map

- `FixedBound` supplies coefficient boxes, polynomial algebra and the diagonal inverse of the Euler operator. `FixedComplete` proves summability for geometric polynomial increments by nested scalar intervals and induction on Horner length.
- `FixedDivide` performs successive linear divisions, covering collisions and endpoints. `FixedIterate` proves one nonlinear correction step. `FixedLimit` proves convergence and the exact residual identity. `FixedUniform` chooses a common radius and recovers the chosen slow-pole coefficient.
- `FixedMatrix`, `FixedResolvent`, `FixedCoefficients` and `FixedLaw` give the generator, solve the first-step linear system and realize a small polynomial by a positive law. `FixedMean` identifies the physical quotient and its compact-coordinate derivative. `FixedCritical` combines these results.
- `FixedSites`, `FixedLevel` and `FixedPad` implement the common instantaneous optimum. `FixedIVT` proves the polynomial intermediate value argument from completeness. `FixedPaid` obtains the delayed optima with one extra degree.
- `FixedDerivative` proves the change of variable for physical derivatives. `FixedRates` converts factors and pads with infinity. `FixedStationary` proves the left eigenvector identity and states all three results with the same generator.
