# Prior-art audit for speed contrast on a Y-shaped search graph

26 December 2026 UTC. The model has three arms, one absorbing endpoint, two reflecting endpoints and ordinary Kirchhoff matching. A single fixed point on a reflecting arm is used both initially and at each instantaneous Poisson reset. The generator on each smooth segment is f″/w. Contrast refers to the ratio of maximum to minimum speed density w. A constant rescaling of w only rescales time and the rate axis. A well counts a local minimum on the closed half-line of rates, so a one-sided minimum at zero counts.

## Exact question and status

[Xu Cao and Wenxuan Xiao, *One Junction Suffices for Arbitrarily Many Optimal Resetting Rates*](https://doi.org/10.5281/zenodo.25275331), [version](https://doi.org/10.5281/zenodo.25275332), December 2026. I checked the indexed manuscript, including Theorems 1.1 and 1.2 and the closing section on geometry, against the public [DataCite metadata](https://api.datacite.org/dois/10.5281/zenodo.25275331). The indexed text states:

> An open quantitative question is how the number of wells depends on a prescribed bound on the ratio of maximum to minimum speed and on the available arm lengths.

The interval result includes strict positive curvature at a stationary point. It does not extend through the addition of a side branch. The Y-shaped construction prescribes arbitrary finite collections of positive global minimizers, with coexistence of zero at a tuned parameter. The construction uses speed concentrations and a small background density. The text explicitly disclaims a uniform contrast bound across examples. It supplies qualitative growth as contrast and geometry are allowed to vary, without a rate in the contrast.

I found no indexed answer to the quoted quantitative question. This is provisional given how recent the source is. In particular I did not independently establish that there are no later versions, unpublished notes or parallel groups pursuing the same question.

## Closest related work

| Source | What the accessible evidence supports | Limit of overlap |
| --- | --- | --- |
| [Fazliakhmetova and Semenov (2026), English version](https://doi.org/10.1134/S0040577926110085), [Russian original](https://doi.org/10.4213/tmf11215) | Both abstracts describe Poisson resetting on a metric graph, including a star and asymmetric boundary conditions. | The abstracts concern probability densities and matching conditions. No count of optimal rates, extrema or contrast law was visible. These are two language versions of the same work. Full text was not verified. |
| [Bénichou and Desbois, arXiv:0810.4636](https://arxiv.org/abs/0810.4636) | Graph diffusion with spatially varying diffusivity, drift and absorbing vertices. Gives graph matching and exit-time methods. | Relevant to the hitting transform. The indexed material does not give a reset-rate landscape bound. |
| [Bressloff, arXiv:2103.06843](https://arxiv.org/abs/2103.06843) | Drift-diffusion and resetting on a semi-infinite Cayley tree, localization and first-passage effects. | Different geometry and control. The indexed material did not indicate a uniform finite-arm well bound. |
| [Non-local boundary value problems and resetting on graphs, arXiv:2209.14135v4](https://arxiv.org/html/2209.14135v4) | Relates nonlocal conditions, random times and Brownian motion on graphs. | Boundary mechanisms and graph interpretation are relevant but do not themselves count optimal Poisson rates. |
| [Menon Junior and Anteneodo, Phys. Rev. E 110, 054111 (2024)](https://doi.org/10.1103/PhysRevE.110.054111) | Reset-assisted search on a heterogeneous bounded interval. | The distinction between different starting and reset positions, and the absence of branching, matter for applying interval results. |
| [Optimization in the first-passage problem of a diffusion with Poissonian resetting, arXiv:2505.19759](https://arxiv.org/abs/2505.19759) | One-dimensional diffusion, transforms and mean first passage or exit with Poisson resetting. | No Y-junction estimate identified. |
| [Abrupt transitions with distributed resetting, arXiv:2507.14483](https://arxiv.org/abs/2507.14483) | Multiple optima and transitions for search with a distribution of reset locations. | Randomized resetting and changing the spatial law are distinct from a fixed reset point. A two-well result by itself should not be advertised as the first coexistence phenomenon in resetting. |
| [Mao and Tian, arXiv:2306.04659](https://arxiv.org/abs/2306.04659) and [unimodality preservation, arXiv:2408.01755](https://arxiv.org/abs/2408.01755) | Monotonicity or unimodality of ratios of transforms and the variation-diminishing properties of kernels. | The constant-speed case admits a continuous nonnegative numerator measure and two denominator atoms. The more general proof only needs positivity after a specific differential operator is applied. A pointwise ratio of the two input densities need not exist. The supplied proof instead uses a differential identity and repeated Rolle counting. The methods of variation diminution are classical. |

The [restart audit](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/952503d07b5222317e323f0a32ea5025ae73c183/restart/prior-art.md) discusses the overlap of Cao and Xiao's finite interpolation with the separate finite-state results. Finite-chain dimension bounds do not give a geometry-uniform continuum bound merely by refining a mesh. Junction counting, Kirchhoff matching and the renewal expression for mean time are established tools. No priority claim is made for the general use of Volterra equations, Jensen's zero counting, Rolle's theorem, the positive cosh kernel or exponential-polynomial zero counts.

## Scope of the sharp constant-speed result

The [upper bound](../junction/homogeneous.tex) gives at most three nonnegative derivative zeros counted with multiplicity, and hence at most two local minima including a possible endpoint. The [coexistence example](../junction/constant.tex) witnesses two wells at constant speed, one at zero. These statements do not imply that two strictly positive minima can occur at constant speed. Nor do they assert attainment of all three derivative zeros.

The same two-well upper bound holds for arbitrary admissible profiles on the path from the start to the absorbing leaf as long as the two remaining reflecting segments each have a constant density. Their densities may differ arbitrarily. In particular the bound covers every profile constant on each of the three arms. The [layer bound](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/952503d07b5222317e323f0a32ea5025ae73c183/junction/layers.tex) gives a further zero count for piecewise constant speed in terms of the number of layers, irrespective of contrast. The general [junction proof](../junction/junction.tex) tackles variable profiles at fixed contrast. A bound alone does not settle optimal dependence on contrast.

## Search record and limitations

The following are representative Exa searches. Native-language queries often returned English records, so their use is not evidence of comprehensive coverage of the corresponding languages.

- "One Junction Suffices" "speed" bounds arm lengths optimal resetting rates Cao Xiao contrast
- "Y-shaped" metric graph resetting optimal rates critical points bound speed absorbing reflecting branch Poisson
- star graph Brownian stochastic resetting number optimal rates arbitrary minima metric graphs diffusive search branch Kirchhoff absorbing targets
- resetting diffusion upper bound number of minima optimal rates search multiplicity contrast diffusion coefficient heterogeneous media speed measure
- exact bound number of optimal reset rates local minima MFPT Poisson restart graph near homogeneous one junction branching star tree 2026 phase transitions
- Cao Xiao "One Junction" coexisting reset rates speed density prescribed speed contrast number of wells available arm lengths site:zenodo.org
- number zeros of ratio of hyperbolic cosine transform cosh variation diminishing Descartes rule positive measures quotient critical points
- первого прохождения на метрическом графе стохастический сброс оптимальная частота звезда поглощение оптимальный возврат неоднородная диффузия
- réinitialisation stochastique graphe métrique étoile temps de premier passage taux optimal diffusion hétérogène vitesse multiplicité minima
- reinício estocástico grafo métrico estrela taxa ótima difusão heterogênea primeira passagem múltiplos ótimos reinicialização
- 随机重置 星形度量图 布朗运动 首达时间 最优重置率 多个极小值

Several neighboring papers were screened through indexed abstracts or excerpts. The search was targeted to first-passage optimization and related analytic tools. It was not a full-text systematic review or an independent specialist assessment.

## Attribution and interpretation of the additional bounds

Cao and Xiao provide the qualitative Y-shaped result, the interval obstruction and the question about quantitative dependence. Our fixed-geometry [lower construction](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/952503d07b5222317e323f0a32ea5025ae73c183/junction/layerslower.tex) differs in supplying an explicit contrast threshold with a minimum inside each of several rate intervals. Their prescribed-rate property is stronger in terms of location. No agreement on exact locations follows from our construction. The clipped-cube fixed point argument is the classical Poincaré–Miranda theorem proved via Brouwer. The general tools for the upper estimates include one-dimensional spectral theory, the Hadamard product, Jensen's formula and elementary Rolle counting of exponential polynomials. Any priority assessment should concern the resulting bounds for this specific family of reset processes. No independent peer review or machine-checked continuum proof is claimed.
