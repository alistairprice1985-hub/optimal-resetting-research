# Checked results on changes in optimal restart rate

Research by AI utilising a research process developed by Alistair David Bates Price. This note describes the Lean proofs accompanying [the switches manuscript](../switches/switches.tex). The alternative arguments below make no independent priority claim.

## Scope

The namespace is `Switch`. The upper bound is proved for the finite Markov chain with its starting distribution fixed. Neither the Newton inequalities nor a Wronskian zero theorem is an external assumption. The computational foundation is Lean 4.28, Std, the repository's ordered-field calculus and an explicit completeness hypothesis `CompleteUnit R` wherever compactness is needed.

* **`eventSwitches`** in `SwitchEvents.lean` takes a negative transient generator A on a list of distinct states. It requires nonpositive off-diagonals, nonnegative row sums, escape from every nonempty subset, and a probability vector. It yields a function M of overhead and reset rate, together with a list of positive costs of length at most ⌊(N−1)/2⌋. For every positive cost C, `Realizes M cs` gives an increasing list of exactly 1 + (copies of C in cs) rates, with membership equivalent to global optimality on the nonnegative axis. Thus existence of minimizers, finiteness of the entire multiset and exclusion of ties at every unlisted cost are included. For each rate the theorem supplies the existing survival-clock model and identifies M with the limit of the elapsed expectations over finite event budgets for each finite law of nonnegative independent waiting charges with the specified mean. This uses an embedded expectation model. Construction of a continuous-time probability space and arbitrary unbounded charge laws remains outside the formalization.
* **`finiteSwitches`**, **`upper`** and **`positiveUpper`** use `FiniteChain.withDelay` directly. The latter two bound every finite choice of distinct costs and ordered subsets of optimizers. A nonempty selection of k additional contacts, all rates positive, requires N≥2k+2. Any selection requires N≥2k+1. The chain can be reducible. A constant model fits the parametric interface by taking every entry independent of its auxiliary argument, as in `eventSwitches`.
* **`lower`** and **`positiveLower`** realize the maximum number of switches at every odd or even state count, respectively. All k copies may be placed at any one prescribed positive cost. The odd case has 2k+1 states and includes rate zero, while the even case has 2k+2 states and exclusively positive tied rates. Every other positive cost has a unique global optimizer. These constructions use a directed serial path and a strictly positive launch law. `repeated` lets the user prescribe the relative positions of the positive contacts, since scaling all transition and killing rates moves the cost and scales all contact rates by a common factor.
* **`dense`** in `SwitchDense.lean` gives a different sharpness result. In every odd dimension at least three a single fully connected generator is fixed before the positive contact rates are specified. For every strictly increasing list of (N−1)/2 positive rates and every tolerance, each sufficiently small positive charge is realizable by a strictly positive starting law within that tolerance of uniform. At this charge, precisely zero and the specified rates minimize, and every other positive charge has one optimizer. This combines the `Fixed.paid` interpolation theorem with the switch bound.
* **`physicalRealizes`** in `SwitchCapacity.lean` works with general lists, including repetitions and multiple distinct costs. Its input is a schedule of ties **on growing prefixes** at the specified costs, with a new winner strictly to the right at each step and the full axis at the end. The result proves exact global realization at the stated sharp count. `Extend` lists the separation and prefix minimum conditions. The proof orders the costs, preserves earlier contacts using the charge law, joins repeated blocks and rules out skipped or additional contacts by capacity.

The missing part of the general converse is constructing such a schedule for arbitrarily many **different** prescribed costs, including the parameter box argument and the perturbation to a reversible path. The Brownian result is separate. The present files do not verify either of those parts.

## Matrix proof

Here is a direct induction used for the Newton inequalities. It also explains why no spectral assumptions appear in the theorem. Write D for det(xI+A), use subscripts for ordinary derivatives, and take x>0. Allow arbitrary nonpositive off-diagonals and nonnegative row sums. G denotes any single principal deletion of D. Work with every principal submatrix, where the same entry conditions hold.

The permutation lemmas `SwitchTerms` and `SwitchPermutation` prove reordering invariance from signed swaps and the identity term. `SwitchExpand` expands the determinant along any chosen head vertex a. Its formula is

    D = (x+Aaa) G − H,

where H is a nonnegative combination of determinants formed from G by replacing a column by a nonnegative vector. For example the replacement vector on the other indices j is −Aja, with weight −Aai at column i. Expanding such a replacement at its replaced index i gives its i-th entry times the next principal deletion, **plus** nonnegative multiples of further replacements. These identities use no pivot division. `SwitchProduct` and `SwitchMinor` differentiate the Leibniz sum to prove D′=Σ G over the single deletions. Consequently Dᵢ>0 through its degree by induction from determinant positivity at x>0, and higher derivatives vanish.

For polynomials F,G write F ≼ G when Fᵢ₊₁Gᵢ ≤ FᵢGᵢ₊₁ for all i. The formal `Below` also records nonnegativity and upper support of the derivative sequence. This comparison is closed under nonnegative sums on the left and propagates transitively along nested deletions. `SwitchArrays` and `SwitchProof` induct on the size to prove G ≼ D, log concavity of the derivatives of D and the corresponding comparison of every nonnegative column replacement with D. Indeed, given H ≼ G,

    Gᵢ Dᵢ₊₁ − Gᵢ₊₁ Dᵢ
       = Gᵢ² + i (Gᵢ² − Gᵢ₋₁Gᵢ₊₁) + Hᵢ Gᵢ₊₁ − Hᵢ₊₁ Gᵢ.

The middle term is omitted at i=0. This is nonnegative by the smaller-size induction. Summing over a gives derivative log concavity because Σ G = D′. The positive-sum expansion of replacements closes the induction. Polynomial continuity gives the result at zero.

The stronger `SwitchHoltz.lean` inequality, `holtz`, is

    (N−i) Dᵢ Dᵢ₊₂ ≤ (N−i−1) Dᵢ₊₁²,    0≤i<N.

For size N−1 the inductive inequality implies that the displayed difference Gᵢ Dᵢ₊₁ − Gᵢ₊₁ Dᵢ is at least N Gᵢ²/(N−i). Sum and use N Σ Gᵢ² ≥ (Σ Gᵢ)². This is the binomially normalized form for the generator class above. The weaker raw derivative inequality suffices for switches.

## Counting proof

`SwitchRank` and `SwitchConservative` prove the rank-one update and restoration identity det(xI+A−κp)=xB(x), with κ the row sums and B the unreduced survival numerator. `SwitchNewton` applies the derivative inequality to xB. For L=xB and ordinary derivatives,

    Eᵢ = Bᵢ Lᵢ₊₁ − Lᵢ Bᵢ₊₁.

At zero, Lᵢ₊₁=(i+1)Bᵢ. Thus raw log concavity already gives Eᵢ(0)>0 through degree d=N−1. The identity (Eᵢ/Bᵢ₊₁)′=Bᵢ Eᵢ₊₁/Bᵢ₊₁² propagates positivity from the last index down, with the last E constant. This avoids a first-failure argument.

Write U=P/B. Let Hᵢ be the determinant with columns B,L,P and rows of derivative orders i,i+1,i+2. The two key polynomial identities in `SwitchJet` give

    (Hᵢ/Eᵢ₊₁)′ = Eᵢ Hᵢ₊₁ / Eᵢ₊₁²,
    ((P′B−PB′)/E₀)′ = B H₀ / E₀².

The second left side is U″. In `SwitchCount`, rational Rolle descent with multiplicities gives fewer than d zeros of a nonzero H₀. In `SwitchSlope`, two tied rates a<b at a given cost have the same supporting line. By Rolle there is a point strictly between a,b where U′ equals the line slope. This is also true at b, and at a if a>0. Another Rolle step gives one interior zero of U″, or two when a>0. No classification of punctured-neighborhood signs or analytic Taylor series is needed. The higher degree of the charged denominator excludes an identically vanishing supporting gap, and propagation rules out H₀ identically zero in the presence of a tie. Rate ordering from `SwitchOrder` keeps the open intervals disjoint. `SwitchModel` combines the bounds. `Switch.lean` exposes the intermediate conditional theorem, then `SwitchFull.lean` supplies its matrix hypothesis.

## Rechecking

With repository prerequisites for DelayExtrema, PaidKnots and FixedPaid compiled, run in this directory

    export LEAN_PATH=.
    for name in Jet Count Slope Order Model Newton Rank Conservative '' Scale Exist Repeated \
                Terms Permutation Expand Product Arrays Minor Proof Full Holtz Positive \
                Bands Capacity List Events Dense
    do
      file="Switch$name"
      lean -j 2 -o "$file.olean" "$file.lean" || exit 1
    done

The modules print dependencies at their endpoints. The consolidated checks in `SwitchEvents` and the `dense` check use only propext, Classical.choice and Quot.sound.
