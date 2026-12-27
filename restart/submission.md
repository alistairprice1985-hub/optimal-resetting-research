# Finite-chain preprint audit

27 December 2026 UTC. AI utilising a research process developed by Alistair David Bates Price.

**Recommendation.** Submit the [19-page preprint](physics.pdf) for AI Track review as an extension of existing work. No matching statement of the full inverse problem or the high-rate parity bound surfaced. This is an internal AI review, without peer review or certification of priority.

## What warrants scrutiny

* The strongest contribution is the freedom to fix an arbitrary irreducible transient generator first and then vary only the common starting and reset law near its quasi-stationary law. The paper prescribes all finite stationary multisets allowed by the effective degree and any eligible set of global minima at a common value. The uniform stationary theorem even allows a common uninterrupted mean, with knots colliding or escaping to infinity.
* With positive delay the paper distinguishes the local cost near the quasi-stationary law from the sharp high-rate order over all starting laws. An even-multiplicity stationary point is a stationary inflection. The extra power of allowable delay in the even case requires the initial mean killing rate to approach zero. The paper now gives the argument that strictly positive killing at all sites precludes this mechanism.
* For the four-state serial preparation in Section 9, restarting can improve the mean for small positive control t exactly when the wait per interruption is below t/136. At zero delay, the optimal rate is asymptotic to sqrt(t/3), but the mean gain is only asymptotic to t^(3/2)/(204 sqrt(3)). At t=0.01 this leading gain is about 2.83 parts per million. It is a mathematical model, with no experimental validation claimed. The graph, exponential clocks, free initial preparation and fresh draws at resets matter.

## Existing results and credit

* [Ray, Mondal and Reuveni, Eq. 26 and following paragraph](https://arxiv.org/abs/1811.08239) explicitly raise universality after a drift-diffusion calculation. [Pal and Prasad](https://arxiv.org/abs/1904.07590) analyze generic linear scaling and tricriticality. These preprints were checked using their indexed primary text. The new state-count result does not challenge those specific models or claim the first example of nonlinear scaling.
* [Cao and Xiao, Section 4, Corollary 4.1](https://doi.org/10.5281/zenodo.25275331) already prove the common-level degree argument for coexistence with zero and achieve that state count by changing the network. Their statement counts the absorbing target. Subtracting one gives the transient count in our paper. The immediate onset bound is a short consequence with a perturbation estimate.
* [Fackrell, He, Taylor and Zhang, Theorem 4.1](https://doi.org/10.1017/S0021900200006963) already identify the maximal algebraic degree and poles for fixed phase-type dynamics. The indexed theorem and its proof were checked. The paper now cites it explicitly. [Bardsley and Wood](https://doi.org/10.2307/2322191) study critical points of positive rational functions. We could not independently read the full theorem statements. No claim of priority is made for the underlying degree, rational-count or realization theory.
* [Avrachenkov et al.](https://arxiv.org/abs/1503.08548) give discrete-time restart equations. [Lindqvist](https://doi.org/10.1002/asmb.2771) considers phase-type systems with restarting. [Evans and Majumdar](https://arxiv.org/abs/1809.01551) analyze refractory periods. [Ahmad and Das](https://arxiv.org/abs/2212.07557) consider overhead effects in diffusions. [He](https://zenodo.org/records/24805511) studies switch costs in Brownian search. These are precedents for the setting and phenomena.
* [Belan](https://arxiv.org/abs/2403.08409) addresses universal properties under optimally tuned Poisson restart. [Vega Coso](https://arxiv.org/abs/2608.15140) studies discrete-time geometric resetting and reset-neutral distributions. Neither paper's indexed text gave an equivalent finite-generator stationary prescription.

## Adversarial checks

I examined all eight TeX sources, including the negative-pole cancellation, normalization and positivity, the change of coordinates near the simple Perron pole, differentiability at collisions via divided differences, uniformity of the large-rate estimates even at uneven separations, and the sign of the high-rate parity estimate. I found no fatal flaw. The local interpolation and large-rate parity arguments are among the portions that still require human scrutiny. The weakest angles for priority are the elementary degree argument and the well-established phase-type linear algebra.

Four SymPy checks passed in this review. Run them from this directory with assertions enabled.

- python3 check_phases.py checks normalized serial weights for N from 3 to 13.
- python3 check_interpolation.py checks 1,402 exact identities across 38 orders.
- python3 check_endpoints.py checks 80 endpoint choices and 1,880 rational evaluations through N=42.
- python3 check_four_state.py checks the example directly from the matrix adjugate, including the slope and scaled gain.

[Formal scope](FORMAL.md) and [real-number statements](../real/Realize.lean) specify which results Lean verifies. The four-state example has an exact algebraic check. Its asymptotic optimization is given on paper. The final preprint used for this audit had SHA-256 68e6db6492bbb7dd71cf67dad365b6f406f337b62cd8e930c89cec48e9ae5b9a.

## Search extension

The [prior-art audit](prior-art.md), [extrema audit](extrema-prior.md), [stationary interpolation check](critical-review.md) and [shared ledger](../literature/search.md) contain earlier searches. A further alphaXiv semantic query covered counts, multiplicities and delayed exponents for fixed chains. Additional Exa searches included these terms.

- fixed generator stationary rate positions prescribing multiple local optima in phase type first passage restart Poisson resetting high rates cost parity
- quasi-stationary distribution optimizing initial distribution Poisson resetting restart multiple optimal rates Krylov phase type prescribed optima 2026
- Bardsley Wood Critical points sigmoidicity of positive rational functions bounds n-1 sign variations Wronskian derivative zero
- Algebraic degree phase type distributions Markov representations invariant Fackrell Qiming He Commault authors title 2010
- One Junction Suffices optimal resetting Cao Xiao corollary 4.1 CTMC minima general bound
- restart optimal high frequency vanishing transition critical exponent phase-type delay mean completion time Ray pal higher order tricritical
- refractory overhead resetting exponents scaling high resetting limit finite Markov chains stationary distribution inverse optimization repeated root 2026
- multicritical optimal restart multiple discontinuous transitions number of stationary points phase-type absorbing Markov chain optimal resetting cost December 2026
- Markov generator phase type restart interpolation sharp exponents high rates delay stochastic resetting site:zenodo.org OR site:alphaxiv.org OR site:github.com

Checks used indexed texts, abstracts and metadata, depending on availability. Books and paywalled papers, alternative terminology and recent or unindexed work remain possible sources of overlap.

A subsequent search in approximation theory identified [Mazure (2004), Theorem 2.2](https://doi.org/10.1016/j.crma.2004.09.031). Its normalized Bernstein basis criterion implies the rational derivative count directly, including multiplicities at the compactified endpoint. The revised preprint explains the reduction in the section on effective dimension. The fixed-generator realization and the parity-dependent delay bound remain the questions of interest for priority.
