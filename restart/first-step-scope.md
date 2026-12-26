# Scope of the Lean upper bound

The main theorem [FirstStep.globalBound](Global.lean) uses a single nonconstant positive-rate witness where the equations hold and the determinant is nonzero. The older local variant below uses a nonconstant germ. Both are included.

`FirstStep.uniform` is the statement for an actual objective M. It uses the order relation M(t,r) ≤ M(t,y) for all nonnegative y sufficiently close to r. It gives positive constants δ and K such that for 0 ≤ t < δ and 0 < r < δ, a local minimum forces N ≥ 3 and r^(N−2) ≤ Kt. It does not assume differentiability of a minimizing branch or a formula for M in terms of determinants.

## Data to supply

1. Use a list of N distinct natural-number state labels and functions H = −Q and p on the labels. Extend entries off the list by zero. Each entry must be representable as c + t b(t) with b bounded on [0,1]. One may rescale a smaller one-sided parameter interval. The starting weights sum to one for each parameter. The algebra does not require inequalities on the generator or probabilities.
2. Supply a list of pairs (σ, sign), with σ injective on the state list and mapping it into itself. For each pair of distinct columns i,j, interchanging σ(i) with σ(j) and negating the sign for every pair in the list must leave the list unchanged up to reordering. The ordinary signed permutation list extended by the identity outside the states has this property. The code takes the property as an explicit hypothesis. It does not generate that list. Its determinant at t = r = 0 must be nonzero.
3. In some nonnegative square about zero, supply solutions x of (rI+H)x = (1+rM)1 with M = px. In the stochastic interpretation x is the vector of remaining mean times, conditioned on the current transient state. Deriving this system from exponential waiting times and proving transience guarantees existence remain outside this formalization.
4. Assume `Varies M`, meaning M(0,r) differs from M(0,0) at positive rates arbitrarily close to zero. This condition is local. For a globally defined nonconstant rational objective nonsingular on the nonnegative axis it follows by the polynomial identity principle. That implication is not part of this Lean theorem.

## Checked steps

`FirstStep.paired` and `duplicate` prove the cancellation of duplicate columns. The proof uses signed column swaps and factors out the affected entries. `cramer` then derives the column identity by multiplying each row equation by a signed product with a missing column and summing. The weighted sum gives M(D−rB) = B in `cleared`. The denominator remains nonzero near the origin by `Chain.near`, giving M = B/A in `ratio`. The proof transfers local minima to that ratio and applies `Chain.uniform`. The polynomial degree reduction and leading cancellation are in `Degree.lean`.

Lean 4.28.0 with Std suffices. With imported modules compiled in the current directory run `LEAN_PATH=. lean FirstStep.lean`. The printed axiom lists for cramer, ratio and uniform contain only propext, Classical.choice and Quot.sound.
