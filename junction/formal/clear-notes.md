# Uniform unit-speed tree

Import `ClearEndpoint` for the whole proof. This uses `Arbor.Medium` with all three speed functions identically one, the target path length normalized to one, junction position b ≥ 0, target segment c > 0, b + c = 1 and reflecting lengths x,y ≥ 0. The ceiling K is arbitrary subject to the medium assumptions. The standard completeness hypothesis is `Upper.CompleteUnit`.

* `Clear.stationary hc g` gives a `Conclusion`. Its `.count` bounds a positive stationary root list with multiplicities by two. Its `.localUnique` identifies any two strictly positive local minima of the rate table.
* `Clear.contacts` bounds a positive root list at one specified horizontal level by three.
* `Clear.physicalUnique` applies directly to `Prism.JunctionLink.physicalMean`. `Clear.localUnique` and `Clear.globalUnique` work with any `Prism.JunctionLink.Result`. The conclusion allows coexistence of a positive minimum and an endpoint minimum.
* `Clear.coefficients` for x + y > 0 gives the three entire nonnegative-coefficient series used by `Variation.Data`. It also proves the quotient identity at zero for the physical function. The normalized coefficient sequence is `Clear.value (x+y) (x-y) (2*b-1)`.
* `Clear.endpointBudget` includes the origin. In addition to n positive stationary roots counted with multiplicity, supply `Clear.Flat f k`, meaning that a table of ordinary derivatives through order k agrees with f on nonnegative inputs and derivatives 1 through k vanish at zero. The conclusion is n + k ≤ 2. Positive-rate derivatives use the signed normalization of `Moments.Ladder`.

The proof uses exponential solutions and Wronskians to identify the transfer matrix (`ClearCos`, `ClearTransfer`). The regulated Volterra iteration gives the cosine coefficients via two integrations of monomials (`ClearCoeff`, `ClearSeries`). Factoring out the vanishing constant term and separating positive series gives `Clear.fitExact`. The physical formula at zero is proved separately. The reflection inequality in `Reflect` provides the increment pattern and `VariationFinal` gives the variation bounds. `ClearJet` verifies the implication from vanishing derivatives at zero to equal consecutive coefficient ratios needed for `VariationEndpoint`. The bare path x = y = 0 uses its own strictly increasing series.

All these conclusions concern unit speed. The theorem does not require a bound on the ratio of the two reflecting lengths. No assertion about arbitrary layers of distinct constant speeds follows from this proof.
