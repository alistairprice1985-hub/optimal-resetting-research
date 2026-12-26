# Prior-art audit of the restart exponent

26 December 2026 UTC. The candidate is a sharp asymptotic upper bound on a **positive local minimizer converging to zero**, plus a matching family of **global** minimizers for every number N of transient states. The most distinctive feature of the examples is that the generator can be held fixed and the initial distribution varied affinely. The search does not establish priority.

## Direct technical overlap

[Xu Cao and Wenxuan Xiao, *One Junction Suffices for Arbitrarily Many Optimal Resetting Rates*](https://doi.org/10.5281/zenodo.25275331), [version record](https://doi.org/10.5281/zenodo.25275332), December 2026. I checked the indexed manuscript text including the interpolation and Corollary 4.1, and verified authorship, title, version and abstract against [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25275331). This appears to be an unrefereed preprint.

**Already present.** Corollary 4.1 writes the hitting transform as P/D, where P has degree at most N−1. The numerator of M−m is (D−P)/r−mP and has degree at most N−1. Counting a zero at the origin and double positive zeros gives their lower bound of 2k+3 states **including** the target for coexistence of zero and k isolated positive optima. This is precisely the polynomial bound used in the new upper estimate. Their Theorem 1.2 makes a discontinuous change of global minimizer with a strict local minimum at zero. Their interval result also treats smooth nondegenerate linear scaling.

**What follows with little additional work.** At a critical endpoint of multiplicity j, differentiating loses one power of r. Bounded parameter derivative then implies r_*^(j−1) = O(t) by stationarity, hence the proposed bound. This is a short consequence of the prior polynomial formula, not an independent new rational degree theorem.

**Adversarial test of the construction.** Their interpolation in Section 4 can also generate related examples by modifying their polynomial. These deductions are ours and should not be attributed to the authors as stated theorems. The essential test is at negative interpolation nodes, not at the positive optimal rates. In their notation M = m + E/(AC). Let E = r^(N−1) − tr. At fixed negative nodes E keeps its sign for sufficiently small |t|.

- For N = 2k+2, use their k+1 poles λ and k nodes μ, interlacing exactly as in their text. E is negative at the negative nodes, just as their original polynomial is. The strict sign and interlacing checks continue to give a positive realization. Their stated local neighborhood of a polynomial with distinct positive wells is not needed here. One repeats the sign proof at the new polynomial.
- For N = 2k+1, k at least one, take k poles λ indexed 0 through k−1 and k nodes μ indexed 1 through k. Choose 1/m < s < μ₁ < λ₀ < μ₂ < λ₁ < … < μₖ < λₖ₋₁. Set δ = ms−1, D₀ = ∏(r+λᵢ), C = ∏(r+μⱼ). Interpolate A of degree at most k−1 at −λᵢ with values λᵢ E(−λᵢ)/[(1+δ−mλᵢ) C(−λᵢ)]. They have signs (−1)^i, matching D₀′(−λᵢ), because E is positive at the negative nodes. Thus A/D₀ has positive residues. Set c = A(0)/D₀(0), N₀ = A/c, N₁ = cC. The polynomial D₁ = [(1+δ+mr)AC+rE]/D₀ − δN₁ is monic of degree k+1 by interpolation. It has D₁(0) = N₁(0)>0 and D₁(−μⱼ) = −μⱼ E(−μⱼ)/D₀(−μⱼ) of sign (−1)^j. Hence its roots are simple negative and interlace the zeros of N₁. Both normalized quotients are positive mixtures. Their two-hub construction gives k and k+1 transient states on its two sides.

In each case M−m has the sign of E. For t positive the global minimizer lies between zero and t^(1/(N−2)), and compact rescaling gives the same leading constant as the draft. This alternative generally varies rates with t. It does not supply the affine-initial-law, fixed-serial-generator restriction. It does show why a claim that no earlier technique could handle even or odd N would be misleading.

## Other primary sources and boundaries

| Source and evidence inspected | Overlap and gap |
| --- | --- |
| [Pal and Prasad, Landau-like expansion](https://arxiv.org/html/1904.07590), transition analysis and [journal version](https://doi.org/10.1103/PhysRevResearch.1.032001) | Derives linear behavior for nondegenerate coefficients and treats simultaneous vanishing of the first two coefficients. The square-root balance follows directly from a cubic objective under transverse perturbation. The new ingredient cannot be the general Taylor-series mechanism. |
| [Abrupt transitions in the optimization of diffusion with distributed resetting](https://arxiv.org/html/2507.14483), Eqs. 23–25 | Reports a cube-root law for the displacement from a critical rate and a square-root law for jump size. Different observables and no transient-state bound. |
| [Critical and tricritical transitions on a ring](https://arxiv.org/abs/2605.08414), abstract | Another continuous-space resetting model with tricritical points. No N-state claim in the abstract. |
| [Rotbart, Reuveni and Urbakh](https://arxiv.org/abs/1509.05071), Eq. 2 and optimality discussion | Laplace-transform formulation and stationary-point characterization predate this work. |
| [Cumani, 1982](https://people.unipmn.it/bobbio/Ph-paper/1-cum-canonical-1082.pdf), canonical forms A and B | Triangular Markov absorption distributions, series representations and equivalence via polynomial numerators are established techniques. The serial/Coxian change of representation should not be advertised as a discovery. |
| [Horváth and Telek, 2007](https://doi.org/10.1080/15326340701300712), abstract | Matches 2N−1 moments to an order-N acyclic phase-type model if feasible. Here M−1 of order N−1 at t=0 means F−1/(1+r) has order N, i.e. the first N−1 raw moments coincide with a mean-one exponential. Feasibility of a non-exponential perturbation with the correct global sign and a fixed generator is an additional condition. |
| [Veinott, 1969](https://doi.org/10.1214/aoms/1177697379), introduction, and [sensitive-optimality thresholds](https://proceedings.neurips.cc/paper_files/paper/2025/file/a86d17b6cd70366d56ab48d2a05a4df1-Paper-Conference.pdf), discussion of Laurent coefficients | Related finite-dimensional discount expansions compare policies as a discount tends to a boundary. The restart theorem optimizes the rate itself along a separate perturbation. No direct equivalence found. |

## Search record and limitations

Representative Exa searches included the following.

- Markov chain state dimension critical exponent optimal restart resetting order higher multicritical stochastic finite chains scaling
- "optimal restart rate" arbitrary critical exponent nonlinear multicritical mean first passage phases finite number states
- random restart optimal resetting rational functions pole zero phase-type Markov chain number of states bounds stationary points polynomial
- "One Junction Suffices" optimal resetting rates critical derivative degree contact arbitrary multiplicity
- "optimal resetting rates" "finite" "coexistence" Markov minimal states prescribing Poisson sharp number Cao Xiao 2026
- Poisson resetting "optimal" higher order flat critical point multicritical exponent order Markov first passage rate 2026 site:zenodo.org
- phase type distributions moments matched first N exponential distribution exact non-exponential acyclic moment matching Coxian exponential identical moments
- rational interpolation phase type distributions finite Markov moments exponential representation matching uniqueness minimal order moments
- Coxian phase type acyclic canonical representation Cumani bidiagonal fixed rates mixture of hypoexponentials Coxian canonical form
- finite Markov decision Blackwell optimality sensitive discount optimality highest order state count Laurent series sharp Veinott n-2

The search found no explicit earlier statement combining the exact vanishing bound, all-N global attainment and fixed rates with affine starting law. This is weaker than proof of novelty. The closest preprint already contains the decisive upper-bound algebra and supports a direct variant of the construction. The candidate is best described as a short extension with a restricted realization. Bibliographic coverage is incomplete, especially for unindexed preprints and proceedings, and several surrounding papers were screened at abstract or excerpt level only.

## Fixed-generator interpolation follow-up

The stronger comparison is whether the *same* transient generator works for every choice of prescribed optimal rates, with only the common start/reset distribution varying. I searched the following separately.

- "optimal resetting rates" "prescribe" multiple minima finite Markov random starting law distribution phase type fixed rates
- "optimal restart" "arbitrarily many" multiple local optimum rates Poisson reset Markov chain mean rational polynomial hitting times
- resetting rate arbitrary optima fixed generator varying initial distribution Markov interpolation phase-type first passage Poisson rate tuning
- arbitrary landscape resetting rates Markov chains rational optimization hitting times generators stochastic reset optimize resetting distributions "optimal rates"

Cao and Xiao again supplied the closest match. Their construction starts at a deterministic hub. Section 4 builds A and D₁ from the prescribed polynomial E and then rebuilds the rates from the resulting rational functions. The endpoint positions or coefficients of the diffusion may change too. They do not state a single generator universal over all lists of rates. Their contact-count lower bound immediately extends to k strictly positive optima alone by omitting the zero endpoint, giving N ≥ 2k+1 transient states. The nontrivial additional claim is uniform realizability at this size.

For comparison, normalizing a degree-(N−1) polynomial with nonnegative roots by the absolute value of its evaluation at −1 gives coefficient absolute sum exactly one. This follows from the alternating signs, including possible zero coefficients. Hence unbounded root locations and collisions pose no compactness problem in coefficient space. For N = 2k+1, choosing each prescribed root twice gives a nonnegative comparison polynomial and therefore k positive global minimizers at the prescribed level. A common generator for all such lists would go beyond the constructions found here. No independent proof of priority is implied.

## Additional database screen

Five Consensus queries returned 499 records and 326 distinct record identifiers after deduplication. This was a machine screen of titles and returned text. Different records can describe the same work. The following are the queries, each with a 100-record limit.

- optimal stochastic resetting critical exponents vanishing restart rate phase transitions tricritical
- finite Markov chains first passage Poisson restart optimal rates multiple global minima
- refractory time delay optimization stochastic resetting continuous transitions critical exponent
- phase type distributions fixed generator initial distribution realization moment matching Coxian
- arbitrarily many optimal resetting rates discrete networks stochastic resetting optimal rate coexistence

I filtered the returned titles and snippets for critical exponents, vanishing or tricritical transitions, higher-order transitions, multiple optima, fixed generators and transient state counts. 3 records matched these specific phrases. I also selected related records by topic. The following seven summaries were fetched for closer inspection. These are bibliographic checks with restricted abstract coverage.

[1] [Comparing the roles of time overhead and spatial dimensions on optimal resetting rate vanishing transitions, in Brownian processes with potential bias and stochastic resetting](https://consensus.app/papers/ahmad-das-comparing-the-roles-of-time-overhead-and-spatial/w:edf31088-636d-47ea-8805-a25a7c74a19d/)

[2] [Stochastic resetting with refractory periods: pathway formulation and exact results](https://consensus.app/papers/garcíavalladares-gupta-stochastic-resetting-with-refractory-periods/w:f006e635-aaf8-4914-b03f-503ddf9a27e5/)

[3] [Critical and tricritical transitions in diffusion with stochastic resetting on a ring](https://consensus.app/papers/juliánsalgado-castrovillarreal-critical-and-tricritical-transitions-in-diffusion/w:08368278-f375-4004-8dba-5a86a0066964/)

[4] [Effects of refractory period on stochastic resetting](https://consensus.app/papers/evans-majumdar-effects-of-refractory-period-on-stochastic/w:c4be650a-68eb-4d80-86c9-e4bd96982aa0/)

[5] [On the Non-uniqueness of Representations of Coxian Phase-Type Distributions](https://consensus.app/papers/rizk-burke-on-the-nonuniqueness-of-representations-of-coxian/w:6fb5185d-228e-4f8c-872a-20f415bd11e2/)

[6] [Necessary and Sufficient Conditions for Representing General Distributions by Coxians](https://consensus.app/papers/osogami-harchol‐balter-necessary-and-sufficient-conditions-for/w:9d359542-081c-49cb-af2d-01eb0b54e500/)

[7] [PH-Invariant Polytopes and Coxian Representations of Phase Type Distributions](https://consensus.app/papers/he-zhang-phinvariant-polytopes-and-coxian-representations/w:3de9a7ce-f4b9-419c-8941-fbcc0413b32a/)

The resetting papers [1–4] concern overhead, refractory periods and transition behavior. The representation papers [5–7] concern nonuniqueness, moment matching, and the geometry of Coxian representations. Their summaries did not indicate the same state-count versus delay theorem or universal fixed serial generator. Abstract screening cannot rule out an implicit consequence of these papers.

Six further Exa queries targeted the delay and interpolation extensions.

- optimal resetting rate vanishing transition refractory time exponent higher order finite Markov chain state bound
- resetting time overhead restart delay critical exponent tricritical scaling vanishing first passage Ahmad Das
- fixed network arbitrary optimal restart rates Markov chains initial distribution prescription multiple optima Cao Xiao
- site:zenodo.org optimal restart arbitrary critical exponents order finite-state Markov resetting rates delay cost
- restart optimization phase-type distributions tunable multiple optimal restart rates arbitrary roots birth death process
- site:arxiv.org refractory period multiple optimal resetting rates continuous transitions restart scaling finite Markov

The preprint of Cao and Xiao again gave the closest match to interpolation. The review also considered [Lindqvist](https://doi.org/10.1002/asmb.2771), whose abstract describes repair and restart upon absorption. Our objective involves interruptions before absorption. The attached search log is an account of the search performed and is not a priority certificate.
