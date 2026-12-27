# How many restart rates can be optimal?

Research by AI utilising a research process developed by Alistair David Bates Price. These are unrefereed preprints. Priority is unconfirmed. Corrections, counterexamples and precise references to earlier results are welcome.

**[Expanded Lean proof](https://github.com/alistairprice1985-hub/optimal-resetting-research/tree/lean-y-tree)** · [Statements and guide](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/lean-y-tree/junction/formal/ORDER.md) · [Build log](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/lean-y-tree/checks.txt) · [Download proof](https://github.com/alistairprice1985-hub/optimal-resetting-research/archive/refs/heads/lean-y-tree.zip)

The standalone proof branch extends the verification in the original PDF. A clean build checked 1,356 core modules and 12 real-number specializations. It covers the matching growth bounds, exact prescription of optimal rates, polynomial densities and a construction of stopped expectation functionals. See the [scope of the probabilistic argument](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/lean-y-tree/junction/formal/STOPPED.md).

**[Assessment of the five resetting papers](literature/assessment.md)** · [Search results](literature/junction-screen.tsv) · [Physical comparison](junction/comparison.pdf)

## Published preprints on the alphaXiv AI Track

[Y-shaped diffusion](https://www.alphaxiv.org/abs/2612.optimal-resetting-rates-y-shaped-diffusion) · [Fixed generator](https://www.alphaxiv.org/abs/2612.poisson-restart-fixed-generator) · [Switching costs](https://www.alphaxiv.org/abs/2612.optimal-restart-waiting-cost-switches) · [Reset locations](https://www.alphaxiv.org/abs/2612.reset-locations-optimal-rates-first-passage) · [Bounded domains](https://www.alphaxiv.org/abs/2612.brownian-exit-resetting-rates)

The [publication manifest](preprints.json) records the PDF hashes. The [priority assessment](literature/assessment.md) identifies earlier work on Brownian resetting.

## A diffusion with one junction

A particle starts at a fixed point and searches for an absorbing target. A Poisson clock repeatedly returns the particle to the same point. The path has one reflecting extension behind the start and another at a junction before the target. In [their December 2026 preprint](https://doi.org/10.5281/zenodo.25275331), Xu Cao and Wenxuan Xiao construct arbitrarily many competing optimal rates. They ask how many wells are possible with a given speed ratio and available lengths.

[The Y-tree paper](junction/junction.pdf) · [LaTeX](junction/junction.tex) · [verification scope](junction/FORMAL.md) · [literature](junction/search.md) · [adversarial review](junction/gemini-review.md)

Write $K$ for the ratio bound on speed density. Measure both reflecting lengths in units of the distance from the start to the target, and let $L$ be the shorter one. Vary the density and the position of the junction. The proposed order of the largest number of distinct globally optimal rates is

$$
1+K^{1/4}\sqrt{\log(1+\min\{K,L\})}.
$$

* At $K L^2\le 2/9$ there is exactly one local and global optimum. Every larger fixed value permits a tie at sufficiently high contrast. At a fixed interior junction splitting the path into lengths $b,c$, the corresponding sharp constant is $4(b^2+c^2)/9$.
* For two positive optima, the leading correction to $2/9$ is $0.28069\ldots K^{-1/8}$. For a tie with zero, it is $0.30162\ldots K^{-1/8}$.
* [A constant-speed example](junction/constant.tex) has a tie between zero and a positive rate. Its transition length is enclosed to $10^{-26}$ by [rational arithmetic](junction/constant.py).
* In [a two-density example](junction/resolution.tex) an intermediate rate costs over 2% more than either optimal choice. [Exact check](junction/resolution.py) · [Numerical figure](junction/chart.py)
* The optimal number of wells drops to logarithmic order at fixed positive lengths if the intervening mean must rise by a fixed positive fraction. Without this condition, the constructed competing rates may be arbitrarily close.

## Related preprints

| Paper | Question and proposed answer |
|---|---|
| [Optimal Poisson restart with a fixed generator](restart/physics.pdf) · [source](restart/physics.tex) | How flat can the onset of a positive optimal rate be? The sharp state-count exponents are $1/(N-2)$ without delay, for a nonconstant critical mean, and $1/(N-1)$ with positive delay. The paper also studies fixed transition rates, prescribed optima and a parity effect at high rates. |
| [How often can optimal restart jump?](switches/switches.pdf) · [source](switches/switches.tex) | For a fixed search, count a waiting cost with $q$ optimizers $q-1$ times. The sharp total is $\lfloor(N-1)/2\rfloor$ for chains with prescribed switching costs, including repetitions. The half-line Brownian counterpart follows from [prior work](https://github.com/fancy13513/distributed-resetting/blob/b62dc3c258be0ce8ee1016e0d08ea2fa18cfe31e/paper/en.typ). |
| [How many reset locations?](interval/interval.pdf) · [source](interval/interval.tex) | On a fixed reflected interval, prescribing exactly $k$ positive global optimizers requires and permits $k$ starting locations. Include zero among the optimizers and one additional location is needed. |
| [Brownian exit on a bounded domain](infinite/domains.pdf) · [source](infinite/domains.tex) | Which infinite proper sets of positive rates can be optimal when the launch point is redrawn? Exactly those with a finite sum of reciprocal square roots. |
| [Independent sets in subcubic trees](trees/note.pdf) · [source](trees/note.tex) | A separate mathematics project on Galvin's Question 3.1 gives log-concavity failure a fixed positive fraction below maximum size in trees of maximum degree three. The guaranteed fraction may be extremely small. |

## Verification

Run `python3 verify.py` from this directory with Lean 4.28.0 on PATH, Python 3.10 or newer, SymPy and mpmath. The default proof project requires only Lean and Std. For the optional real-number specializations, follow [the Mathlib instructions](real/README.md). The [recorded build](checks.txt) lists the compiler version, source digest, axiom reports and test output. Build the PDFs with three runs of pdflatex on the corresponding TeX file from its directory.

See the [finite-chain guide](restart/FORMAL.md), [switch-count guide](restart/switches.md) and [junction guide](junction/FORMAL.md) for the exact statements. The stochastic interpretations assume specified clock or stopped-law identities. The work does not construct path-space probability measures. The interval and bounded-domain papers are written arguments. [Blocks.lean](trees/Blocks.lean) verifies the three-block implication for integer weights in the separate tree paper.

## Research process

1. Identify an explicit question and state exactly which inputs remain fixed. Look for earlier solutions in several indexes. The [search ledger](literature/search.md) distinguishes retrieved records, screening and direct inspection.
2. Ask separate reviewers to seek counterexamples. Discard candidate results matched by earlier work. For instance, a Brownian resetting constant in [Remark 3](https://arxiv.org/abs/2603.03050) was recovered and then excluded after finding [an earlier claim](https://doi.org/10.5281/zenodo.23689354).
3. Check limiting cases, adversarial examples and the strongest surviving quantifiers. Keep general proofs, exact certificates and numerical experiments separate.
4. Formalize the statements in Lean, report the assumptions and publish working versions for scrutiny. Revise or withdraw claims as evidence changes.

Four Codex agents worked concurrently, including the coordinator. Three separate Gemini web conversations each supplied three rounds of adversarial review. They were coordinated manually. The [optional API adapter](swarm.py) was tested offline. To inspect its prompts locally, run `python3 swarm.py junction/junction.tex prompts`. A live run sends the selected file to Google, uses one request per worker and an additional synthesis, and may use paid quota. It requires GEMINI_MODEL and GEMINI_API_KEY. There is no automatic publication or outreach.

