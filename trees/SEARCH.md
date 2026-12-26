# Degree-three candidate and prior work

Search date 26 December 2026 UTC. I searched for families of trees of maximum degree three with a failure at distance at least a fixed positive fraction of the independence number, for unbounded tree orders. A degree-three example at one fixed distance, a sequence of many terminal failures, or the unrestricted version of the problem does not by itself establish this statement.

## Closest sources

- [Galvin, Question 3.1](https://arxiv.org/html/2502.10654v2) asks for a linear distance without a degree constraint. His Question 3.2 records Bencs's question about the number of breaks. The present claim concerns the former with an additional degree constraint.
- [Kumar, Zenodo 24695382](https://doi.org/10.5281/zenodo.24695382) and [manuscript](https://github.com/hapybeing/galvin-question-31-proof/blob/v1.0.0/galvin_question_31_proof.tex). The proof uses a fixed four-vertex path, a constant root occupation probability near two thirds, and branching at least 19 or 17 depending on interval choice. The full source retrieved from GitHub does not appear to use long paths to push the occupation probability toward one.
- [Anonymous, Zenodo 24726699](https://doi.org/10.5281/zenodo.24726699), [manuscript](https://github.com/ipitchford/tree-log-concavity-linear-gap/blob/v0.1.0-candidate/manuscript.tex), [release](https://evidencepress.org/releases/tree-log-concavity-linear-gap/). The proved result uses one pendant leaf and branching at least 11. The open problems explicitly suggest varying the frontier gadget to lower activity and improve the location of a break. Our proof uses a higher activity for a different purpose. Our use of separated clusters and the fixed-point recursion is indebted to this preprint and Kumar. Both complete LaTeX sources were retrieved via GitHub after the Zenodo site returned HTTP 403. DataCite metadata supplied the release links.
- [Bautista-Ramos, Theorem 3 and Corollary 3](https://arxiv.org/html/2610.04172). Same trees, different limit. For each fixed binary height at least three, sufficiently long odd extensions give a number of breaks bounded below by a Jacobsthal number depending on height. This does not fix the path length while increasing the height or show a linear distance.
- [Koebis, Theorems 1 and 4](https://hexagonmath.org/2612.03085). Subcubic examples with k consecutive terminal failures in order Θ(k log(k+2)) for margin one. Since the independence number of a tree is at least half its order, those k guaranteed failures alone reach only a vanishing fraction.
- [Cortés Anzurez](https://github.com/luisjosuecortes/galvin-trees-log-concavity). The effective criterion and Lean proofs concern the different height-two Galvin construction with unbounded degrees.
- Related records screened through abstracts or search results include [diameter-four examples](https://doi.org/10.5281/zenodo.24238469), [consecutive failures](https://doi.org/10.5281/zenodo.21740615), [Fan on perfect matchings](https://arxiv.org/abs/2610.18340) and [Bautista-Ramos et al. on linear recurrences](https://doi.org/10.1007/s00373-026-03054-4).

## Representative Exa queries

- Galvin constant fraction log concavity failures trees linear distance alpha 2026 resolved
- Galvin question 3.1 subcubic degree three trees fixed proportion perfect matching log concavity independence 2026
- subcubic trees linear distance log concavity breaks Galvin binary trees hard-core fugacity fixed fraction barrier 2026 2027
- "subcubic" "Galvin" "linear fraction" log-concavity fixed point trees preprint
- "log-concavity" "binary" Galvin independence "fixed fraction" paths subcubic December 2026 finite ratio

## Decision

The search found no prior proof of the degree-three statement. This is a candidate extension of existing techniques. Priority remains uncertain, particularly for recent preprints, unindexed work and stronger results phrased using different terminology. The argument gives no improved numerical endpoint and no conclusion about unimodality. The draft is unrefereed. Only the integer three-block implication has been verified with Lean 4.19.0 using the standard library. Run `lean Blocks.lean` to reproduce that check.
