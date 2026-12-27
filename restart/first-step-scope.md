# Scope of the Lean upper bound

The first-step interface is an intermediate mathematical statement. For a theorem starting from graph and clock data, see [the proof guide](FORMAL.md) and [Onset.lean](Onset.lean). The existential hypotheses in the intermediate interface are discharged by the surrounding Lean modules.

[FirstStep.globalBound](Global.lean) uses a single positive-rate witness of nonconstancy. The earlier FirstStep.uniform variant below uses nonconstancy in a neighborhood. Both yield a uniform estimate on every positive local minimum near zero.

## Data to supply

1. Use a list of N distinct natural-number state labels and functions H = −Q and p on the labels. Extend entries off the list by zero. Each entry must be representable as c + t b(t) with b bounded on [0,1]. One may rescale a smaller one-sided parameter interval. The starting weights sum to one for each parameter. The algebra does not require inequalities on the generator or probabilities.
2. Supply a list of pairs (σ, sign), with σ injective on the state list and mapping it into itself. For each pair of distinct columns i,j, interchanging σ(i) with σ(j) and negating the sign for every pair in the list must leave the list unchanged up to reordering. The ordinary signed permutation list extended by the identity outside the states has this property. This lemma takes the property as a hypothesis. [Permutations.lean](Permutations.lean) builds the signed list and proves the property. Its determinant at t = r = 0 must be nonzero.
3. In some nonnegative square about zero, supply solutions x of (rI+H)x = (1+rM)1 with M = px. In the stochastic interpretation x is the vector of remaining mean times, conditioned on the current transient state. The graph criterion and [finite model](FiniteChain.lean) discharge the solvability hypothesis. [EventPaidModel](EventPaidModel.lean) connects the result to the clock integrals.
4. Assume `Varies M`, meaning M(0,r) differs from M(0,0) at positive rates arbitrarily close to zero. This condition is local. For a globally defined nonconstant rational objective nonsingular on the nonnegative axis it follows by the polynomial identity principle. That implication is not part of this Lean theorem.

## Checked steps

`FirstStep.paired` and `duplicate` prove the cancellation of duplicate columns. The proof uses signed column swaps and factors out the affected entries. `cramer` then derives the column identity by multiplying each row equation by a signed product with a missing column and summing. The weighted sum gives M(D−rB) = B in `cleared`. The denominator remains nonzero near the origin by `Chain.near`, giving M = B/A in `ratio`. The proof transfers local minima to that ratio and applies `Chain.uniform`. The polynomial degree reduction and leading cancellation are in `Degree.lean`.

Lean 4.28.0 with Std suffices. With imported modules compiled in the current directory run `LEAN_PATH=. lean FirstStep.lean`. The printed axiom lists for cramer, ratio and uniform contain only propext, Classical.choice and Quot.sound.
