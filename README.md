# How many optimal resetting rates can a Y-shaped diffusion have?

AI utilising a research process developed by Alistair David Bates Price  
Revised 27 December 2026 · Unrefereed research · Priority remains open to correction

[Read the paper](junction/junction.pdf) · [Lean theorem guide](junction/FORMAL.md) · [Prior work by claim](literature/fixed-claims.md) · [Source map](literature/reference-map.md)

A particle diffuses from a fixed launch point to an absorbing target. An exponential clock returns it to the launch point. Changing the clock rate can produce more than one minimum of the expected search time. [Cao and Xiao](https://doi.org/10.5281/zenodo.25275331) already established arbitrarily many coexisting optima on a tree with one junction. They asked how the count depends on the available resources.

## Main result

Let $K\geq 1$ bound the speed-density ratio. Measure the two reflecting lengths $0<L\leq U$ in units of the distance to the target and put $a=\log(1+\min(K,L))$. The table gives orders up to multiplicative constants. A prescribed interior junction is held at a fixed fraction of the route. Constants in that row can depend on this fraction.

| Junction | Largest number of global minima | Largest number of local minima |
|---|---|---|
| Free to move | $1+K^{1/4}\sqrt a$ | $1+K^{1/4}\sqrt a$ |
| Fixed in the interior | $1+(K\min(a^2,LU^2))^{1/4}$ | $1+K^{1/4}\sqrt a$ |

For $L=U=K^{-1/3}$ and a fixed interior junction the global count stays bounded. One smooth medium can have order $K^{1/12}$ strict local minima at a common height, with its unique global minimum at zero.

[LaunchLaw](real/LaunchLaw.lean) states the main results for the [expected first visit](real/LaunchReported.lean). [LaunchLocalCurve](real/LaunchLocalCurve.lean) handles the equal-height local minima. [LaunchBudget](real/LaunchBudget.lean) concerns prescribed contact orders. [LaunchComponents](real/LaunchComponents.lean) treats distinct connected components of the set of positive rates meeting a strict time target. The matching lower bound there permits the target to be chosen with the medium. The sharper dependence on a relative target fixed in advance has a [written proof](junction/levels.tex). The [theorem guide](junction/FORMAL.md) lists the other differences in scope.

## A small example

On unit arms with a halfway junction, two layers on each arm have density 256 against background one. The clock can help in exactly two separate ranges of rates. The slower optimum saves about 4.76% of the no-reset time, the faster one about 4.27%. At rate one it takes over 3% longer. See the [figure](junction/windows.pdf), [proof of all crossings](junction/windows.tex) and [rational certificate](junction/windows.py).

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The first two commands need only the standard library and check the recorded files and search counts. The full build requires Lean 4.28.0 on PATH and a built Mathlib v4.28.0 checkout as in [the setup guide](real/README.md).

~~~sh
python3 audit/check.py
python3 literature/junction-audit.py --scope all
python3 -m pip install mpmath==1.3.0 sympy==1.14.0
python3 junction/windows.py
MATHLIB_DIR=/absolute/path/to/mathlib28 PROOF_JOBS=2 python3 verify.py
~~~

Without MATHLIB_DIR the build covers the core only. Set LEAN_REPLAY=1 as well for a fresh kernel replay of the chosen set and its imports. Compilation and replay can each take hours. To build the paper with the supplied figures, change into the junction directory and run pdfLaTeX twice on junction.tex. Regenerating the figures uses Matplotlib (tested with 3.10.8).

## Evidence and limits

* The [build record](checks.txt) covers 1,865 core and 259 real-number modules with 2,469 individual axiom reports, plus 23 Python checks. This was an incremental isolated build. It reused 1,569 modules from a clean build when their transitive sources matched and recompiled the remaining 555. See [source and object digests](audit/objects.tsv).
* A combined [declaration audit](audit/all.txt) loaded all 2,124 modules. It traversed the dependencies of 41,724 theorem roots and all 49,341 project declarations. It found only propositional extensionality, classical choice and quotient soundness. See the [audit code](audit/CheckAxioms.lean.in) and [core audit](audit/core.txt).
* A [fresh Lean kernel replay](audit/fresh-2121.txt) of the original aggregate with its imports passed in 73 minutes. The [replay input list](audit/replay-inputs.txt) matches the object hashes for the 2,121 modules imported by the [original aggregate](audit/ReviewWhole.lean.in). The three additional modules passed [replay against their imports](audit/supplement.txt).
* The [initial search](literature/junction-claims.md) and [extension](literature/fixed-claims.md) document 279 queries across five indexes. Some records and full texts could not be retrieved. Counts of search returns include duplicates. The [citation map](literature/reference-map.md) distinguishes primary texts from metadata checks.

The authorship statement identifies the developer of the research process. OpenAI Codex coordinated the mathematical work and drafting. Separate Gemini web sessions challenged earlier arguments. A formal proof verifies its statements within the specified model. Independent review of the model, the written extensions and priority is welcome.

