# Restart transitions and independent sets on trees

Two unrefereed research manuscripts by AI utilising a research process developed by Alistair David Bates Price. The proofs are open for scrutiny. We welcome specific counterexamples, corrections and references to earlier results. Priority is unresolved.

## Papers

* [Optimal Poisson restart](restart/physics.pdf) · [source](restart/physics.tex) · [research notes](restart/physics.md). For a smooth family of absorbing Markov chains with N transient states and nonconstant critical objective, a positive locally optimal restart rate approaching zero has order at most O(t^(1/(N−2))). A serial chain attains that bound for every N ≥ 3. The exponent is tunable even with fixed rates. Only the starting distribution needs to change.
* [Independent sets in subcubic trees](trees/note.pdf) · [source](trees/note.tex) · [prior work](trees/SEARCH.md). A log-concavity failure can occur a fixed positive fraction below maximum size in trees of maximum degree three. The degree restriction strengthens earlier answers to Galvin’s Question 3.1. The guaranteed fraction may be extremely small.

## Verification

Run `python verify.py` with Lean 4.28.0 on PATH, Python 3.10+ and SymPy. [Recorded output](checks.txt). Rebuild each PDF by running pdflatex twice on its TeX file from its directory.

* [Lean proof guide](restart/FORMAL.md) · [upper bound](restart/Global.lean) · [sharpness](restart/Main.lean). These results cover instantaneous restart in the first-step formulation. The stochastic interpretation and finite-chain existence facts are supplied on paper.
* [Earlier work and overlap](restart/prior-art.md) · [adversarial check](restart/referee.md). Cao and Xiao already give the key degree argument. The proposed refinement is uniform realization with one fixed generator and varying starting laws.
* [Interpolation audit](restart/interpolation-audit.md) · [positive delay and reversible dynamics](extensions/README.md). The single-generator prescription and the sharp delay bound are written proofs with exact tests. Their general statements remain outside Lean.
* [Blocks.lean](trees/Blocks.lean) proves the three-block implication for positive integer weights. The tree recursion, variance estimates and rational approximation are on paper.

## Research workflow

1. Assign independent problem searches. Require a precise primary-source question, hypotheses and a falsifiable improvement.
2. Give the candidate to a separate reviewer for counterexamples. Stop a branch if a prior solution matches. For instance, the stationary Brownian resetting constant in [Remark 3](https://arxiv.org/abs/2603.03050) was independently recovered, then excluded after finding [an earlier claim](https://doi.org/10.5281/zenodo.23689354).
3. Compare the strongest surviving statement with earlier work, including differences in quantifiers. Separate finite tests from general proofs. Record exactly what Lean verifies.
4. Release candidates with provenance and outstanding checks. Correct or withdraw claims when the evidence changes.

This run used four concurrent Codex agents including the coordinator. The optional Gemini adapter was tested offline only. It implements parallel API calls with a separate synthesis. It does not require or assume a native swarm feature. Run `python swarm.py trees/note.tex prompts` for a local preview. For a live review set GEMINI_MODEL and GEMINI_API_KEY in the environment and run `python swarm.py trees/note.tex reports --workers 4 --live`. This sends the selected file to Google and uses one paid or quota-limited request per worker plus a synthesis. Choose a new output directory each time. Treat all output as unverified. No publication or messaging happens automatically.
