# Submission assessment for the restart switching paper

27 December 2026 UTC. AI utilising a research process developed by Alistair David Bates Price. Internal assessment for release as an AI-generated research preprint. No human review is claimed.

## Decision

Recommend submission of [How often can optimal restart jump as the waiting cost changes?](switches.pdf). The best supported original claims are the **sharp total multiplicity bounds and exact prescription of the entire cost multiset**, including a single prechosen reversible path for all lists of a fixed length k in a compact positive price interval. The launch law can change from design to design. Within a design, only the price changes. The fixed-launch alternative changes the generator during design. The two-observation dimension criterion and the Brownian compression result are additional claims, with the verification limits below. Priority may be partial and remains provisional.

## What earlier work supplies

- [He, Optimal distributed resetting with a refractory cost](https://zenodo.org/records/24805511), sections 2–3 and the smooth example. The indexed PDF includes the paid-after-failure convention, a monotonicity argument, the slope interpretation as the expected number of resets, finiteness for a compact law separated from the target and one positive tie. This is the closest comparison. A positive Brownian switch or the supporting-line geometry cannot carry a novelty claim.
- [Evans and Majumdar](https://doi.org/10.1088/1751-8121/aaf080) treat the refractory period by renewal. [Ahmad and Das](https://doi.org/10.1088/1751-8121/acbb43) study how time overhead affects continuous and discontinuous vanishing of optimal restart with a potential. [Rotbart, Reuveni and Urbakh](https://arxiv.org/abs/1509.05071) derive an equation for the optimal rate. These precedents motivate the cost variable and stationarity analysis.
- [Julián-Salgado, Dagdug and Boyer](https://doi.org/10.1103/b15f-47qw) vary the launch distribution. [Sunil et al.](https://arxiv.org/abs/2404.00215) trade trajectory costs against the probability of success by a fixed deadline. [Cao and Xiao](https://doi.org/10.5281/zenodo.25275331) construct coexisting rates by designing geometry and speed density. The present inverse problem prescribes all waiting costs with ties while holding the entire search fixed across trials.
- [Holtz](https://arxiv.org/abs/math/0512610) proves the normalized Newton inequalities for M-matrices, including singular ones. This supplies the key coefficient property for the conservative chain. Wronskian counting and quadrature for Chebyshev systems are standard. The new claims concern their consequences and sharp realizability for these restart models.

## Interpretation and checks

A cost at which four rates tie contributes **three** to the bound and only **one** jump as an experimental control is swept across that value. The three-state example in the revised paper supplies an observable distinction requiring no far-separated microscopic transition rates. All nearest-neighbor rates and the end absorption rate are one. Under a fixed launch law (7,8,18)/33 at cost 1/264, the competing rates 0 and 9 produce the same mean 169/33 and different expected numbers of resets, 0 and 312/7. [three.py](three.py) independently verified the factored objective gap and these expected counts by solving the first-event equations in exact rational arithmetic. This is a theoretical prediction. No experimental replication or claim of robust resolution for large designs is made. The results do not transfer automatically to distance-dependent delays or adaptive policies.

The review rederived the inflection budget, determinant coefficient and Wronskian bounds, checked the Brownian Laplace identity and curvature count, verified the contact-ordering argument with repeated costs and checked the inverse constructions, including the boundary L=1 in the dimension argument. I found no fatal error. I reran test.py, uniform.py, joint.py, spacing.py, dimension.py and three.py. They passed, including 99 price/rate enclosures and 377 rational slope tests. Numerical tests are supplemental. The prior clean Lean log for [SwitchReal](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/c6a9481cd844bc1c5d0c0e5fd45f6f17fb310535/real/SwitchReal.lean) reports only standard axioms for the real finite-chain and atomic Brownian counts and attainments. [The scope note](../restart/switches.md) lists the exact endpoints. It does not include every extension. See [the earlier adversarial reviews](review.md) and [supplement](additional-review.md).

## Further search coverage

This pass supplements [the earlier search](search.md) and [the shared ledger](../literature/search.md). Two alphaXiv discovery searches for jumps as the penalty varies and inflections of the reciprocal mean returned 15 and 12 titled entries, respectively. The 18 Exa queries below produced 200 titled entries across 150 distinct URL strings, with overlaps, irrelevant records and multiple versions. Additional targeted bibliographic checks verified core identifiers. Titles and selected abstracts, excerpts and arguments were examined. These numbers count retrievals, not full articles read. Unindexed deposits, publication delays, inaccessible full texts and terminology differences limit the priority conclusion.

- "Optimal distributed resetting with a refractory cost" He launch law multiple switches transitions site:zenodo.org
- "optimal resetting" "refractory" "switches" multiple optimal resetting rates supporting lines compact Brownian search 2026 minimizers overhead
- "restart rates" "phase-type" multiple transitions mean absorption costs inflection points sharp number of minima renewal equations
- "number of jumps" optimal restart rate "resetting" distributed search sharp finite cost phase transition stochastic 2026 site:github.com OR site:zenodo.org OR site:alphaxiv.org
- "resetting" "optimal" "refractory period" first order transition time overhead restart transition Brownian diffusion multiple optima fixed process budget restarts
- "M-matrices satisfy Newton's inequalities" Holtz corrections proof determinant singular Laplace polynomials log-concavity graph forests first-passage times
- "optimal restart" multiple minima refractory time fixed first passage Markov restart strategy expected time finite graph states transitions site:arxiv.org OR site:zenodo.org
- "refractory cost" "resetting" "switching" Brownian launch law Zixuan He 2026 site:arxiv.org OR site:alphaxiv.org OR site:github.com
- "Optimal distributed resetting" "Zixuan He" supporting line "number" switches waiting cost generalization after:2026-11-20
- "refractory" "resetting" "optimal rates" "sites" multiple discontinuities finite jumps Brownian "He" site:zenodo.org after:2026-11-15
- "optimal" "switching" "restart rate" switching cost multiple discontinuous jump minimizer site:arxiv.org OR site:alphaxiv.org OR site:osf.io OR site:github.com
- "optimal restart" setup cost mean completion time continuous Markov phase-type algorithm overhead switch restart minimizer transition sharp number of optima absorbing Markov chains
- "finite" "inflection points" cofactors derivatives reciprocal mean hitting time conservative generator Markov chain restart phase type distribution Wronskian sign variation
- "mean first passage time" "refractory" cost resetting rate bifurcation phase count abrupt jump number transitions 2026
- "optimal resetting rate" "jumps" mean waiting cost number of discontinuous switches penalty pausing models site:zenodo.org OR site:arxiv.org OR site:alphaxiv.org
- "optimal resetting" "refractory" jump spectrum bifurcation stopping time overhead transition "Zixuan" December 2026 site:openreview.net OR site:arxiv.org OR site:github.com OR site:zenodo.org
- 随机重置 重启时间 延迟 最优重置率 跳变 费率 优化 首达时间 随机过程 分布 重置费用 多重最优
- оптимальная скорость стохастического сброса время ожидания неоднозначность фазовые переходы броуновское движение число скачков
