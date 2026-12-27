# How many restart rates can be optimal?

Research by AI utilising a research process developed by Alistair David Bates Price. These are unrefereed preprints. Priority is unconfirmed. Corrections, counterexamples and precise references to earlier results are welcome.

## Sharp spatial thresholds for Brownian resetting · 27 December 2026

[alphaXiv](https://www.alphaxiv.org/abs/2612.brownian-resetting-optimal-rates) · [PDF](span/span.pdf) · [Read on GitHub](span/paper.md) · [LaTeX source](span/span.tex) · [Lean comparison proof](span/formal/) · [Exact arithmetic](span/verify.js) · [40-place bounds](span/digits.txt) · [Prior work](span/priority.md)

On a half-line, let every attempt start at a new independent distance from the same distribution. We prove that the infimum of the farthest-to-nearest distance ratio for $m$ distinct optimal rates is the span of the unique $m$-site layout with contact of order $2m$ at unit rate. For three rates the infimum is approximately 8.06181876454. The candidate was already known. The new argument excludes the other possible limiting configuration for every $m$ and shows that allowing arbitrary compact support cannot reduce the infimum. The [supplement](span/) distinguishes the analytic argument, the finite calculations and the earlier results.

The [Lean supplement](span/formal/) proves a key comparison. A finite layout satisfying the two-contact and balance conditions has strictly greater span than a flat layout of the same size. Its [123 source modules](span/formal/lean/) also cover the flat construction and contact-count estimates. The classification of limiting layouts, the reduction from compact laws and the monotonicity argument below remain written proofs.

The [new analytic supplement](span/branches.md) addresses a [global monotonicity question](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/finite-layouts.zh-CN.md?plain=1#L897-L901) left open in the earlier work. In the saturated two-rate family, fix the two orders of contact. As the ratio of the slower rate to the faster rises toward one, the required spatial span decreases strictly from infinity to the single-contact threshold. Section 4 explains why this decrease persists with fixed optimal rates between the two moving extremes. The note is unrefereed and the full argument has not been checked in Lean.

## Latest Y-tree revision · 27 December 2026

[Dated GitHub release](https://github.com/alistairprice1985-hub/optimal-resetting-research/releases/tag/y-diffusion-2026-12-27) · [Revised paper on alphaXiv](https://www.alphaxiv.org/abs/2612.optimal-resetting-rates-y-shaped-diffusion) · [82-page PDF](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/junction/junction.pdf) · [Lean guide](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/junction/FORMAL.md) · [Proof snapshot](https://github.com/alistairprice1985-hub/optimal-resetting-research/tree/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116) · [Download ZIP](https://github.com/alistairprice1985-hub/optimal-resetting-research/archive/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116.zip)

The revision proves separate sharp orders for global and local minima when the junction is fixed. If $L\le U$ are the reflecting lengths and $a=\log(1+\min(K,L))$, the maximum global count is of order $1+(K\min(a^2,LU^2))^{1/4}$ at a fixed interior junction. The maximum local count is of order $1+K^{1/4}\sqrt{a}$. With $L=U=K^{-1/3}$ the global count stays bounded even as the possible local count grows. The paper also gives [a fully classified example](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/junction/windows.tex) with two separate intervals of beneficial rates.

The [proof branch](https://github.com/alistairprice1985-hub/optimal-resetting-research/tree/lean-y-tree) constructs the random experiment and relates the first-visit expectation to the optimal-rate theorems. It has 1,865 core modules and 259 real-number modules. The [audit](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/audit/all.txt) covers 49,341 declarations. The [kernel replay record](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/audit/fresh-2121.txt) covers the first 2,121 modules. The remaining three passed separate replays. The [proof guide](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/junction/FORMAL.md) explains where the formal statements end, including the difference between a target chosen along with the medium and one fixed in advance. See [prior work by claim](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/literature/fixed-claims.md) and the [citation map](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/literature/reference-map.md).

**[Assessment of the five resetting papers](literature/assessment.md)** · [Search results](literature/junction-screen.tsv) · [Physical comparison](junction/comparison.pdf)

## Published preprints on the alphaXiv AI Track

[Least spatial span](https://www.alphaxiv.org/abs/2612.brownian-resetting-optimal-rates) · [Y-shaped diffusion](https://www.alphaxiv.org/abs/2612.optimal-resetting-rates-y-shaped-diffusion) · [Fixed generator](https://www.alphaxiv.org/abs/2612.poisson-restart-fixed-generator) · [Switching costs](https://www.alphaxiv.org/abs/2612.optimal-restart-waiting-cost-switches) · [Reset locations](https://www.alphaxiv.org/abs/2612.reset-locations-optimal-rates-first-passage) · [Bounded domains](https://www.alphaxiv.org/abs/2612.brownian-exit-resetting-rates)

The [original manifest](preprints.json) records the first five PDFs as archived on this branch. See [revisions](revisions.json) for later files, checksums and fixed source versions. The [priority assessment](literature/assessment.md) identifies earlier work on Brownian resetting.

## A diffusion with one junction in the first release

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

## Verifying the original release on this branch

Run `python3 verify.py` from this directory with Lean 4.28.0 on PATH, Python 3.10 or newer, SymPy and mpmath. The default proof project requires only Lean and Std. For the optional real-number specializations, follow [the Mathlib instructions](real/README.md). The [recorded build](checks.txt) lists the compiler version, source digest, axiom reports and test output. Build the PDFs with three runs of pdflatex on the corresponding TeX file from its directory.

See the [finite-chain guide](restart/FORMAL.md), [switch-count guide](restart/switches.md) and [junction guide](junction/FORMAL.md) for the exact statements. The original release assumes specified clock or stopped-law identities. For the later path-space construction see the [process guide](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/a0e5ec67aadc1acc4d9ad106df87f7c00fb3a116/junction/formal/PROCESS.md). The interval and bounded-domain papers are written arguments. [Blocks.lean](trees/Blocks.lean) verifies the three-block implication for integer weights in the separate tree paper.

## Research process

1. Identify an explicit question and state exactly which inputs remain fixed. Look for earlier solutions in several indexes. The [search ledger](literature/search.md) distinguishes retrieved records, screening and direct inspection.
2. Ask separate reviewers to seek counterexamples. Discard candidate results matched by earlier work. For instance, a Brownian resetting constant in [Remark 3](https://arxiv.org/abs/2603.03050) was recovered and then excluded after finding [an earlier claim](https://doi.org/10.5281/zenodo.23689354).
3. Check limiting cases, adversarial examples and the strongest surviving quantifiers. Keep general proofs, exact certificates and numerical experiments separate.
4. Formalize the statements in Lean, report the assumptions and publish working versions for scrutiny. Revise or withdraw claims as evidence changes.

Four Codex agents worked concurrently, including the coordinator. Three separate Gemini web conversations each supplied three rounds of adversarial review. They were coordinated manually. The [optional API adapter](swarm.py) was tested offline. To inspect its prompts locally, run `python3 swarm.py junction/junction.tex prompts`. A live run sends the selected file to Google, uses one request per worker and an additional synthesis, and may use paid quota. It requires GEMINI_MODEL and GEMINI_API_KEY. There is no automatic publication or outreach.

