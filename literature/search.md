# Supplementary search ledger for the resetting papers

26 December 2026 UTC. AI utilising a research process developed by Alistair David Bates Price.

This is a supplement to the manuscript-specific literature notes. The aim was to falsify claims of novelty, including by looking for close translations across probability, potential theory, circuit theory and numerical analysis. Record counts describe retrieval and keyword screening. They do not count papers read. Version groups and different indexes overlap. We reviewed selected abstracts, theorem statements and accessible texts, including the closest competing statements. Unavailable material, unpublished work, non-English sources, recent deposits and delayed citation indexing remain blind spots. We cannot certify priority.

## Public deposit metadata

Queries to [DataCite](https://api.datacite.org/dois) with page size 1000 returned all reported rows for the following searches. The title count uses the first title, with leading and trailing whitespace removed and Unicode case folded. Across the six lists there were 2,041 rows and 1,333 distinct title strings. The wide searches include many unrelated results. We filtered for relevance using terms for resetting, first passage, multiple optima, jumps, exponents, branch geometry and variants in titles and descriptions. A search by the two author names was used to look for sequels, without assuming identity from a name match alone.

| Rows | Titles | Query |
|---:|---:|---|
| 333 | 243 | `titles.title:(resetting OR "Poisson restart" OR "stochastic restart") AND publicationYear:2026` |
| 987 | 604 | `titles.title:(restart OR "first passage" OR "first-passage" OR "mean hitting" OR "optimal rates" OR "first arrival" OR "rapid search") AND publicationYear:2026` |
| 220 | 212 | `titles.title:("stochastic resetting" OR "optimal resetting" OR "stochastic restart" OR "Poisson restart" OR "under restart" OR "optimal restart" OR "diffusion with resetting" OR "resetting rate" OR "reset rate") AND publicationYear:[1900 TO 2025]` |
| 110 | 95 | `descriptions.description:("optimal resetting" OR "optimal restart rate" OR "Poisson resetting" OR "Poisson restart" OR "resetting rates" OR "stochastic resetting") AND NOT titles.title:(resetting OR restart)` |
| 19 | 15 | `descriptions.description:("phase-type" OR "phase type") AND descriptions.description:("first-passage" OR "resetting" OR "restart" OR "hitting time")` |
| 372 | 188 | `creators.name:"Cao, Xu" AND creators.name:"Xiao, Wenxuan" AND publicationYear:2026` |

## Scientific indexes

The additional alphaXiv search returned 10 entries. Its question was "Which preprints including AI work give bounds on the number of competing optimal Poisson resetting rates, also with relative barriers between minima, on a Y-shaped diffusion or a metric tree with prescribed reflecting lengths and speed contrast? Check sharp uniqueness thresholds, stationary-rate count or arbitrary prescription for Brownian reset distributions, and critical exponents or extrema in finite Markov chains with and without delay."

The four SciSpace queries below returned 20 entries each. The request for 50 per query did not produce 50 records.

- What extremal density designs for vibrating strings or metric trees use one interval of high density to optimize two spectral levels, Weyl responses or passage times? papers:50
- What sharp bounds on the number of minima of the mean absorption time under stochastic resetting assume a minimum barrier height or a bound on the diffusion contrast? papers:50
- Do first passage processes with refractory cost, a finite phase-type distribution and Poisson restart have high-rate parity effects or a universal scaling exponent when the optimal restart rate vanishes? papers:50
- How does total positivity of the squares of nonoscillatory Sturm-Liouville solutions allow a two-moment interpolation with density constraints for a one-dimensional string? papers:50

The Scite searches returned 483 rows covering 462 distinct DOI strings. We used the abstracts and titles to screen for the relevant model and mathematical questions. The large middle query returned many unrelated fields and was sampled.

| Rows screened | Reported hits | Search |
|---:|---:|---|
| 218 | 218 | "stochastic resetting" AND (heterogeneous OR "metric graph" OR "optimal diffusivity") |
| 80 | 2112 | ("vibrating string" OR "string density") AND ("bang-bang" OR "extremal" OR "optimal density") |
| 185 | 185 | ("Poisson restart" OR "optimal resetting") AND ("exponent" OR "overhead" OR "refractory") |

## Additional Exa web searches

The following groups contain 780 entries across 518 distinct URL strings. Multiple links may refer to a single paper. Generic searches often returned unrelated problems, especially for the words restart, rate, string and barrier. These results overlap with the earlier manuscript-level searches.

### Thresholds

50 result entries, 44 distinct URL strings in this group.

- "2/9" "optimal resetting" diffusion "branch" arm speed contrast global minimum multiplicity optimal restart rates Y metric graph
- "uniqueness" "optimal resetting rate" Poisson absorption stochastic resetting tree Y metric graph uniform bound critical points speed contrast short reflecting branches Brownian mass density
- "coexistence" optimal resetting stochastic restart rates deterministic start 1/12 2/9 first-order transitions on star tree diffusion positions branch lengths threshold density
- "Y-shaped" "resetting" optimal first passage "wells" speed density critical length sharp threshold Brownian motion 2026 Cao Xiao DOI 10.5281/zenodo.25275331
- "one junction suffices" stochastic resetting effective upper bound speed contrast analytic 2026 followup wells time search diffusion first order diameter finite lengths after:2026-12-15

### Finite models and infinite prescriptions

120 result entries, 103 distinct URL strings in this group.

- "optimal resetting" "arbitrarily many" optimal rates discrete prescribed Poisson minima critical order multiple minima first passage Coxian phase-type finite states irreducible
- "quasi-stationary" "optimal restart" critical exponents first passage stationary rates restart Markov chains local minimal reset rates polynomial
- "Poisson restart" "critical exponent" asymptotics Reuveni Ray finite absorbing phase-type chain kinetic transition nonuniversal overhead resetting delays
- "resetting rate" "critical exponent" Ray Reuveni exponent optimal near transition resetting phase change first passage tricritical universal linear
- "number of critical points" rational functions "Bardsley" Wood derivative positive coefficients ratio Chebyshev unimodality biochemical binding curves
- "prescribed" "optimal resetting rates" infinite series Brownian domain stationary rates optimal reset distribution 1/sqrt Blaschke sums
- "Brownian" "resetting" "infinitely many" optimal rates distributions first passage point minima sum set spectral inverse exit rate Blaschke
- "resetting rates" "minima" infinite prescribed Brownian motion killed domain multiple minima critical points distribution Poisson quasi stationary density Laplace inverse spectrum discrete
- "critical points" Chebyshev rational function "Cauchy" infinite interpolation radical Stieltjes Blaschke derivative rational approximations double poles Müntz
- "prescribe" "optimal restart" number optimal resetting rates choice of optimal restart distribution finite CTMC speed contrast "One Junction"
- "Cao" "Xiao" "One Junction Suffices" "Galvin" "Alistair" reset new result phase transition finite chain multiple minima statistical physics papers
- stochastic resetting "stationary points" optimal resetting to distribution radius Brownian arbitrary number of local minima multiple phase transitions resetting with cost renewal search refractory delay critical points inverse design

### Barriers

120 result entries, 91 distinct URL strings in this group.

- "resetting rates" "barrier" "minima" optimal stochastic resetting distinct equal minima first passage restart phase transitions ratio barrier height
- "separated" "optimal restarting rates" "global minima" stochastic search Poissonian first passage metastability speed measure tree diffusion
- "multiple minima" optimal mean first passage resetting finite branched graphs barriers minimum depth contrast speed density bottleneck search reset intervals
- "One Junction Suffices" quantitative question wells separated "speed" reflecting ends phase transition Y graphs "Cao" "Xiao"
- "mean first passage" "resetting" number of minima log periodic oscillation speed measure diffusion restart rate barriers sharp phase transitions
- "optimal resetting rates" infinitely many coexisting minima inverse design logarithmic scale comb stochastic resetting phase transition coexistence
- "sharp" "resetting" MFPT restart rates critical extrema number layers log contrast diffusion heterogeneity "Y-shaped" tree Brownian motion
- "how many" wells "optimal reset" rates minima transitions landscape tradeoff heterogeneous potentials MFPT observations multiplicity resolution reset rate arbitrary
- "mean first passage time" "resetting" coexistence two optimal rates triple point phase transition resetting ensemble discontinuous transition multiple optimal rates bifurcation barrier relative height
- "optimal resetting" "bounded" nonuniform diffusivity "Y-shaped" tree star graph speed arm lengths gradient stationary global extrema upper bounds reset rates phase transition
- "log-periodic" "resetting" "first-passage" discrete scale invariance optimal rate oscillations logarithmic contrast fractal minima choice restart rates
- "mean completion time" "restart" extremal number of optima stochastic resetting well-separated approximation ratio logarithmic search universal schedules resetting independent algorithms first passage

### Critical points and delayed restart

100 result entries, 86 distinct URL strings in this group.

- "restart" "quasi-stationary distribution" "optimal resetting" Poisson rate zeros phase type critical points survival polynomial irreducible
- "refractory period" "optimal resetting" scaling high restart rate sharp upper bound small delay multiple extrema first passage stochastic resetting overhead
- "even" "odd" "resetting" multiplicity delay high stationary rates Poisson restart asymptotics refractory distribution absorption parity effects phase type
- "critical points" "quasi-stationary" parametric first passage Poisson restart rates inverse interpolation prescribed optima Chebyshev rational functions constrained polynomial derivatives
- "optimal reset" "fast resetting" overhead cost limits inverse power law multiple transitions rate vanishing refractory delays Levy Brownian exit
- "restart" "sharp" critical exponent phase type tunable optimal rates Markov chains state bound small delay pole placement "Ray" "Reuveni"
- "stochastic resetting" "prescribed" optimum stationary minima critical list construction arm phase transition finite chain arbitrary independent clock mean delay cost universal exponent
- "sign patterns" Chebyshev space prescribed stationary multiset rational functions derivative denominator fixed polynomial pole placement critical points real rational loss functions restricted positive coefficients
- "optimal Poisson restart" finite state Markov chains number optimal rates multiple restart minima Levy "Bates" "Cao" after:2026-12-14
- "Cao" "Xiao" "resetting" "critical" number of extrema QSD "upper bound" phase-type first passage CTMC irreducible generator high-rate parity optimum after:2026-12-15

### One-band problem and priority

170 result entries, 156 distinct URL strings in this group.

- "optimal resetting" "bang-bang" variable diffusion coefficient speed density optimization restart rate reflect arms material constraints minima spatial profile
- "optimal resetting" "single interval" speed density position dependent diffusivity optimization contrast mean first passage transitions Brownian search heterogeneous tree
- "Krein strings" "bang-bang" inverse spectral optimization vibrating string density bounds eigenvalue gap optimal interval first two eigenvalues
- "bang-bang" "density" vibrating string optimization ratio spectral gap single interval two eigenvalues fixed end Sturm-Liouville comparison Wronskian
- "bang-bang" optimal control inverse Laplace transform Stieltjes function interpolation extremal densities Dirichlet to Neumann admittance two frequencies string vibrating rod
- Chebyshev system squares of solutions Sturm Liouville total positivity Wronskian products of eigenfunctions nonoscillation criterion optimization vibrating string density
- "Markov moment problem" "bang-bang" two moments canonical interval constraints Chebyshev systems bounded density moment matching extremal Markov Krein
- "optimal diffusion" "first passage" bang-bang material density control inhomogeneous diffusivity optimization mean absorption stochastic resetting rate cost
- "metric tree" shape optimization speed density bang bang string single junction spectral gap Neumann boundary Sturm Liouville vibrating string inhomogeneous composite membrane
- "one junction suffices" "speed density" "contrast" bang bang reset rate barriers prescribed ratio competing optimal rates spatial variation before:2026-12-28
- "contrast" "resetting" "arms" metric graph diffusion bang bang design "Cao" "Xiao" number of wells contrast bound speed variation site:hexagonmath.org
- "coexistence" resetting rates density arm lengths "contrast" hitting phase transition site:zenodo.org 2026
- "resetting" Poisson stochastic "minima" first passage optimal mean site:hexagonmath.org 2026
- optimal resetting rates multiplicity finite "optimal" phase-type first passage "critical exponents" restart site:alphaxiv.org
- prescribed optimal resetting rate multiple distribution minima first passage Brownian site:zenodo.org density restart refractory Zixuan He Xu Cao
- Y diffusion tree stochastic resetting inverse optimal restart rates coexistence history terms site:researchsquare.com OR site:osf.io OR site:preprints.org
- "rearrangement" optimization speed diffusion competing extrema density two constraints bounded string vibrating minima bang bang moment problem Lagrange multiplier

### Changing the cost

60 result entries, 44 distinct URL strings in this group.

- M matrices Newton inequalities principal minors sums char polynomial log-concavity Holtz singular Laplacian directed forests
- "resetting" "coexistence costs" refractory period stochastic resetting phase transitions number of jumps optimal rates fixed delay Markov chains
- "resetting" "number of jumps" optimal restart rate varying delay refractory costs critical points deterministic resets chains Poisson rate
- "resetting" "waiting costs" multiple optimal rates jumps bound finite Markov chain delay Zixuan He coexistence
- "multisite" "optimal distributed resetting" multiple optimal rate supported finite positions jump costs "transition" resetting diffusion refractory 2026
- mean first passage multiple optimal resetting rates upper bound number discontinuous phase transitions refractory costs activation stochastic resetting first order

### Finite-contrast corrections and jump counts

160 result entries, 125 distinct URL strings in this group.

- "K" "one junction" stochastic resetting quantitative number of wells speed density ratio arms Cao Xiao 2/9 1/8 correction threshold late December 2026
- "optimal resetting" "branch" phase coexistence critical region asymptotic first-order transition speed contrast Krein diffusion graph sharp threshold constant
- "0.28069479" "resetting" finite contrast one junction graph stochastic wells speed scaling
- "two positive" "optimal resetting rates" speed contrast tree distinct global minima prefactor one eighth power stochastic resetting coexistence
- "critical" optimal resetting "rate" 1/8 singular perturbation finite contrast branching diffusion graph junction wells cost phase coexistence
- Weyl impedance Krein string bounds derivative of reciprocal Stieltjes density uniform lower bound ratio variation first passage optimization
- "optimal distributed resetting" "coexistence" refractory cost how many jumps number phase transitions n reset sites induction sharp costs Brownian inverse
- "phase-type" "delay" "jump" many optimal restart rates overhead discontinuous transitions Poisson restart finite-state theorem cost of restart
- "restart" "mean completion time" "coexistence" transition as restart cost changes number of optimal rates renewal search on graphs lower envelope inflection points phase type
- "multiple" "optimal resetting rates" resetting problem cost phase discontinuous transition finite chain site:zenodo.org OR site:github.com OR site:arxiv.org OR site:alphaxiv.org
- "refractory" resetting support arbitrary distinct coexistence jumps waiting costs Poisson reset rate Brownian phase change 2026 after:2026-12-01
- "stochastic resetting" "one junction" optimization rates critical thresholds "Zixuan He" before:2026-12-28
- "M-matrices" Newton inequalities for characteristic polynomial normalized coefficients Hu Holtz proof counterexamples log concavity eigenvalues
- "critical points" "inflection points" rational function with positive coefficients log concave Newton quotients Wronskians enzyme kinetics Markov chains ratios bound second derivative
- "Wronskian" "ratios" "log-concave" log concave denominator rational functions Chebyshev derivative second derivatives bounds inflection points
- "optimal restarting" "overhead" phase transitions statistical physics resetting cost jump number sharp phase type stochastic thermodynamics timer


## Follow-up on 27 December 2026 UTC

A further Exa sweep used Chinese, Russian, Spanish, French, Portuguese and Japanese terms, then looked for very recent work, citations and postings. This returned 150 entries across 119 URL strings within this sweep. We screened titles and checked selected extracts. Search-language selection did not ensure local coverage. The service returned mostly English publications even for queries in other languages, and its results ignored several time restrictions. Search counts overlap with the previous work.

- "随机重置" "最优重置率" 多个极小值 分支 扩散 首达时间 异质 2026
- "随机重置" "首次通过" 重置率 多稳态 扩散 一维 最优问题 首次通过时间 三叉树
- "стохастическим сбросом" "оптимальная" диффузия первый проход минимумов скорость сброса ветвление
- "reinicio estocástico" "tasa de reinicio" tiempos de primer paso múltiples mínimos difusión árboles
- "réinitialisation stochastique" "premier passage" diffusion plusieurs minima optimum graphes métriques
- "reinicialização estocástica" tempo médio de primeira passagem taxa ótima mais de um mínimo heterogênea grafos
- "リセット" "初通過時間" 確率的 拡散 最適 リセット率 複数 極小 木
- "one junction suffices" optimal Poisson resetting speed contrast competing optima reply bound DOI 25275331 after:2026-12-16
- "wells" "reflecting" reset rates metric network first passage diffusion after:2026-11-15
- "Cao" "Xiao" search rates optimal restart coexisting optimal rates Y diffusion 2026 after:2026-12-16
- stochastic resetting large number optima speed contrast heterogeneous diffusivity star graph first passage local minima stationary rates after:2026-12-12
- site:zenodo.org stochastic resetting optimal rates diffusion speed density 2026 stationary after:2026-12-16
- site:alphaxiv.org first-passage optimal restart minima wells phase transition graph resetting diffusion 2026 after:2026-11-01
- site:osf.io diffusion resetting optimal restart minima stochastic speed trees 2026
- site:arxiv.org "resetting" "multiple minima" "optimal" first passage rate 2026 diffusion

The closest result in this round was again Cao and Xiao's [original question](https://doi.org/10.5281/zenodo.25275331). We found no solution to the speed and lengths problem among these hits. Several neighboring results deserve explicit distinctions.

* [Fazliakhmetova and Semenov](https://doi.org/10.1134/S0040577926110085) treat Poisson resetting on a metric graph. Their abstract describes density profiles, boundary conditions and examples including a star. It does not announce a bound on the number of optimal rates. The paper is cited in the junction manuscript.
* [Newton and Vega Coso](https://arxiv.org/abs/2611.27853) characterize two-point restart laws preserving an exit-side probability, and study parameter identification and reconstruction. That spectral inverse problem concerns exit probabilities and profiles.
* [Menon Junior](https://doi.org/10.17771/pucrio.acad.74070) discusses first passage under spatially varying diffusion and resetting. Its abstract describes one-dimensional environments and monotonic profiles. We did not find a junction-count theorem in the available description.
* [Random Walk on T-Fractal with Stochastic Resetting](https://doi.org/10.3390/e26121034) studies a recursive graph family through generating functions. Both the process and geometry differ from the fixed three-arm diffusion here.
* [He](https://zenodo.org/records/24805511) studies a penalty per actual reset, and proves finite ties for compact support away from the origin. The example with a smooth distribution establishes two tied rates at one cost. The separate cost manuscript addresses how many ties may occur and which costs can be prescribed.


## Additional checks on zero counting, 27 December 2026 UTC

A further twelve Exa searches returned 120 entries with 105 distinct URL strings. Several queries recovered [Cao and Xiao](https://doi.org/10.5281/zenodo.25275331). We saw no second quantitative solution in the screened items. This is a targeted search for overlapping conclusions and proof techniques. The terms include neighboring problems where the physical motivation is absent.

* [Bonaccorsi et al.](https://arxiv.org/abs/2209.14135) study nonlocal conditions for Brownian motions on graphs and Feller–Wentzell diffusions with jumps. An existing theory of the process is compatible with the new count question.
* [Global reset optimization with distinct starting and reset locations](https://zenodo.org/records/24666080) concerns separate launch and reset sites. [Sharp compact-target search ratios](https://zenodo.org/records/24806408) varies the law of the target with wall resets. The Y test fixes the starting and resetting position to be one and the same and optimizes the clock rate.
* [Abakumov, Baranov and Belov](https://arxiv.org/abs/1312.6706) study localization for spaces of Cauchy transforms. [Zeros of sums of Cauchy kernels](https://arxiv.org/abs/2312.03143) treats zeros of meromorphic sums. [Multi-level Hermite–Padé approximants](https://arxiv.org/abs/2001.08276) address approximation and zero location in perturbed Nikishin systems. The specific estimate needed here concerns real critical points after multiplying by one pole polynomial, with a second sign-controlled pole sum and a bounded analytic remainder. We make no priority claim for the general ingredients, including weighted Rolle arguments, interlacing, comparison on disks or Cauchy estimates.

- "one junction" "optimal resetting" "number of wells" speed ratio 2026 preprints graph Cao Xiao quantitative answer
- "One Junction Suffices for Arbitrarily Many Optimal Resetting Rates" citations follow-up speed density
- "25275331" "resetting" tree optimal speed ratio wells December Zenodo 2026
- "resetting" "Y-shaped" diffusion optimal rates geometry wells shorter length reflecting arms metric tree bounded contrast
- "resetting" "Kirchhoff" "lengths" Brownian star graph reset to start transition multiple local minima optimal reset intensity diffusion
- "first passage" optimization sharp multimodal resetting "speed density" K optimal rate Y-shaped diffusion graph stochastic reset phase transition count
- Krein strings spectral pole counting speed measure dual sharp eigenvalue density bounded uniform optimal lengths maximum oscillations
- Chebyshev system with extra poles analytic coefficient Cauchy kernel Stieltjes functions zero counting derivatives Rayleigh theorem Nikishin sign changes perturbation
- bounding the number of zeros of sum Stieltjes transforms perturbation meromorphic function using Bernstein inequality total positivity Rolle real poles
- quantitative valency Stieltjes transform derivative zeros smooth remainder Blaschke rational Chebyshev systems nonoscillation poles Ilyashenko
- maximum number of zeros of Cauchy transform variation diminishing real meromorphic weighted Wronskian pole denominator Chebyshev Abelian integrals
- Stieltjes functions sign changes derivatives generalized Fourier Budan Descartes rational function bound Chebyshev systems log concave elementary symmetric ratios


## Layered media and nonlinear Fourier analysis, 27 December 2026 UTC

Twelve searches in Exa gave 120 entries across 106 distinct URLs. The discrete synthesis route was evaluated against the following adjacent work.

* The Schur recursion for a layered acoustic medium is classical. See [Yagle and Levy](https://doi.org/10.1121/1.391062), [Bruckstein and Kailath](https://doi.org/10.1137/1029075) and [Bardan](https://doi.org/10.1007/978-3-322-89417-5_17). They motivate layer stripping and equal travel-time grids. We do not claim this technique.
* Discrete Laguerre functions and coefficients of Blaschke powers are treated by [Schipp and Soumelidis](https://doi.org/10.71352/ac.34.223), [Girard](https://msp.org/pjm/1973/47-2/pjm-v47-n2-p11-p.pdf) and [Szehr and Zarouf](https://arxiv.org/abs/1701.02358). The bound used here controls a linear combination via two coefficient energies uniformly as the disk automorphism approaches the boundary.
* [Lawrie](https://arxiv.org/abs/2606.23645) designs waveguide networks. [Abundo](https://arxiv.org/abs/2410.16889) studies inverse first passage. [Newton and Vega Coso](https://arxiv.org/abs/2611.27853) include an inverse problem for exit-channel data. None of the statements we inspected supplied the quantitative answer for a fixed-point reset on a Y with a speed budget.
* The nonlinear Fourier interpretation led to [Alexis, Mnatsakanyan and Oganesyan](https://arxiv.org/abs/2610.01711). An independent derivation of the open radius 1 in Question 3 was removed from consideration for priority when a [public source by Jaime Nistal and OpenAI Codex](https://github.com/n1stal/conjecture-lab/blob/main/catalogue/baxter-four-questions.md) reported the same radius. In the GitHub repository the resetting and refractory searches gave no hits. Inspection of results for reset rate, optimal restart and Xiao gave unrelated topics. Web and repository searches can miss recent or unindexed research.

- Inverse scattering transmission lines Schur recursion l1 norm Wiener reflection coefficients discrete layers impedance jump small reflection finite synthesis acoustic Goupillaud
- prescribed reflection phase finite lossless line synthesis Schur algorithm layer peeling transfer functions acoustic inverse discrete Wiener algebra bound l^1
- time domain reflectometry inverse problem scattering trace stability sum logarithm impedance jumps small data transmission line ℓ1 reflection coefficients layer stripping
- Schur polynomials coefficients absolute sum Geronimus Verblunsky reflection coefficient Schur function Wiener algebra sharp bound local Lipschitz Baxter theorem
- discrete Laguerre polynomials Wiener norm powers Blaschke factor automorphism subspace polynomial coefficient general Bernstein Carlson inequality Fourier 1 norm
- substitution of disk automorphism Laguerre Wiener algebra coefficient norm of polynomial smoothness variation n factor h uniform near boundary Blaschke
- Laplace transform algebra resolvent Laguerre function Carlson inequality functional calculus Mobius transform Cayley power bounded absolute integral inverse
- inverse design diffusions networks metric graphs frequency response admittance Sturm Liouville prescribed oscillations active reset first passage Laplace transform
- exact allocation of minima multiple wells derivative of first hitting time restart rate optimizing mixed restart cost speed geometry resetting Y shaped diffusion
- Zenodo rate resetting diffusion arbitrary number of optimal resetting rates in networks graph efficiency multiple phase transitions moving restarts speed contrast December 2026
- constraint on minimum and maximum diffusivity optimizing stochastic reset switching transitions multiple optimal rates for diffusion on tree resetting Brownian zero first correction
- branching diffusion reset first passage optimum inverse design metric star graph molecular search speed contrast degenerate critical rates repeated minima occupation density


## Crossref, Europe PMC and additional citation searches

27 December 2026 UTC. The [screening script](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/952503d07b5222317e323f0a32ea5025ae73c183/literature/screen.py) documents the exact public API queries, duplicate rules and keyword filters. Run `python3 literature/screen.py data --download` in a clean checkout. Query rankings and records change. The five Crossref title queries were “stochastic resetting”, “optimal resetting”, “first passage restart”, “resetting transition” and “stochastic resetting Brownian”. Each returned the first 1,000 ranked works, including many irrelevant records. Europe PMC returned all 253 matches to the quoted disjunction “stochastic resetting” OR “optimal resetting” OR “first passage under restart”. The combined 5,253 rows yielded 2,865 DOI or fallback title keys. Of these 1,155 had nonempty abstracts after stripping markup. Screening matched 514 keys on broad topic words and 50 on narrower words for competing optima, geometry or optimization. The 50 titles were screened, and pertinent passages from selected abstracts were compared with the proposed statements. Scite also returned a first page of 20 of 618 results for `("optimal resetting" OR "optimal restart" OR "stochastic resetting") AND ("multiple minima" OR "coexistence" OR "metric graph" OR "tree" OR "branched")`. OpenAlex returned HTTP 429 and is excluded. These retrievals overlap the earlier passes and are not a census of papers.

* The original Russian [random walk on metric graphs](https://doi.org/10.4213/tmf11215) and the [English version](https://doi.org/10.1134/S0040577926110085) describe boundary conditions and probability densities with Poisson resets, including examples on star and loop graphs. The abstract does not state a bound on distinct optimal rates.
* [Double-cone channels](https://doi.org/10.1063/5.0235855), [concentric spheres](https://doi.org/10.1103/PhysRevE.105.034109), [barrier potentials](https://doi.org/10.1103/PhysRevE.105.044134) and [dimension and overhead](https://doi.org/10.1088/1751-8121/acbb43) give clear priority for discontinuous changes in optimal restart in some bounded environments. Two absorbing boundaries, changing geometry or an external bias can change the phase diagram. Several transitions as a model parameter varies need not give several equal minimizers on a single curve.
* [Two resetting points](https://doi.org/10.1103/PhysRevE.109.024134), [distributed resetting](https://doi.org/10.1103/b15f-47qw) and [two sites on a ring](https://doi.org/10.1103/2fsc-jkq8) already study switching between optimal rates and criticality. Here every restart returns to the same fixed point, also the initial point, and one of three leaves absorbs. A claim to have discovered coexistence, a discontinuous transition, or criticality in resetting generally would be incorrect.
* None of the reviewed descriptions states the joint length and contrast law, prescription with polynomial reflecting densities at that order, or the constant-density stationary bound on this Y tree. For papers without complete accessible text, an abstract comparison cannot exclude an internal result or a direct corollary. Earlier notes stating that it was unknown whether a constant-speed Y can have two positive minimizers predate the checked proof in [ClearEndpoint](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/c6a9481cd844bc1c5d0c0e5fd45f6f17fb310535/junction/formal/ClearEndpoint.lean).

