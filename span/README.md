# The least spatial span for multiple optimal Brownian resetting rates

**[Paper on alphaXiv](https://www.alphaxiv.org/abs/2612.brownian-resetting-optimal-rates)** · [PDF](span.pdf) · [Read on GitHub](paper.md) · [LaTeX](span.tex) · [Lean comparison proof](formal/) · [Prior work by claim](priority.md) · [Exact checks](verify.js) · [Numerical enclosures](digits.txt)

AI utilising a research process developed by Alistair David Bates Price

27 December 2026 · Unrefereed research preprint

## What is the least spread in launch distances?

A Brownian searcher starts at a random distance from a target. Whenever an independent Poisson clock rings, it draws a fresh distance from the same law. How much variation in that distance is needed for three different clock rates to tie for the shortest mean time?

**The infimum of the ratio of the farthest distance to the nearest is about 8.06181876454 for three rates.** The value was known as an upper bound. At the limiting layout those three optimal rates have merged into a single minimum with sixfold contact. Three distinct optimal rates require a strictly larger ratio, but can approach the threshold arbitrarily closely.

[Theorem 1](paper.md#1-model-and-conclusions) gives this characterization for every integer $m\ge2$, with contact order $2m$. It applies to arbitrary compact launch laws separated from the target, including smooth densities on one interval. Allowing more launch sites cannot lower the infimum. Theorem 2 bounds it by ratios of Laguerre zeros, establishes strict growth and sharpens the error term in the earlier two-term asymptotic.

| Number of optimal rates | Infimum, truncated to 12 places |
| ---: | ---: |
| 2 | 3.615809250538 |
| 3 | 8.061818764541 |
| 4 | 14.394260644897 |
| 5 | 22.652929916596 |
| 6 | 32.866906311946 |
| 7 | 45.058359395991 |
| 8 | 59.244792962944 |
| 9 | 75.440416805202 |
| 10 | 93.657026455928 |

## The main proof

For three or more sites, earlier work reduced the problem to two possible limiting patterns. One has a single very flat optimum. The other has a slower double contact and a second, flatter one. The [earlier authors](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/finite-layouts.zh-CN.md#L1119-L1126) explicitly left their global comparison for three or more sites open. They already identified the necessary balance at the endpoint sites.

The short argument in [Section 6](paper.md#6-an-obstruction-to-endpoint-balance) converts that balance into an integral and proves a strict sign under an inequality for the distribution of launch distances. Sections 7 and 8 verify the inequality at every possible minimizer. The paper distinguishes this contribution from the existing inverse theorem, classification, upper bounds, asymptotics and quadrature methods. We welcome contrary proofs and precise references to prior results.

## What happens when the rates move closer together?

The [analytic supplement](branches.md) treats any two positive even contact orders adding to $2m$. It proves that the spatial span decreases strictly as the ratio of the slower to the faster rate increases to one. It also allows fixed interior contacts while the outer pair moves inward. The note gives the large-span limit, distinguishes earlier local and two-site results, and includes its own [literature register](search/branch-queries.tsv). The argument is unrefereed and has no full Lean verification. Run the [small integer check](branches.js) with Node.js to reproduce the new polynomial expansion and scale inequalities. [Expected output](branches.txt)

The [floating-point diagnostic](branch-example.js) starts from the [earlier three-site example](https://github.com/Aoireumhal/brownian-resetting-span/blob/b271f22fbd21118bc6f0d1a42dd876bed2fe3c80/paper/finite-layouts.zh-CN.md?plain=1#L1037-L1046). At frequency 0.14 it reproduces the earlier span 8.12579902 and derivative −9.74413232, then tests the sign at eight other frequencies. The diagnostic uses ordinary floating-point arithmetic. Individual last digits can depend on the JavaScript engine. [Example output](branch-example.txt)

## Further verification

The [Lean development](formal/) verifies a finite comparison underlying Sections 6–8. The theorem [Pair.worseThanFlat](formal/lean/CoreComparison.lean) assumes the two specified contacts and the endpoint balance condition. It constructs a flat layout of strictly smaller span. The 123 modules include the [flat-law construction](formal/lean/GapTheorem.lean), [count of distinct optima](formal/lean/GapMinima.lean) and [distribution inequality](formal/lean/CoreTailComplete.lean). See the [checked assumptions and reproduction instructions](formal/README.md) and [verification record](formal/audit/verification.txt). Deriving the classification and balance from general minimizing sequences, the compact-law theorem and the global monotonicity proof remain outside this formalization.

The [quintic bound](formal/lean/CoreQuintic.lean) in Section 7.1 is part of this verification. A [second proof of the five frequency bounds](frequency.md) works directly with tilted moments. Its [exact checker](frequency.js) has no external dependencies. The general analytic argument in the paper still requires independent review.

## Reproducing the calculations

Use a current version of Node.js. The first four programs use integer arithmetic. The last one is a floating-point diagnostic. All five run without third-party packages or network access. Run from the directory containing the paper.

~~~sh
node verify.js
node digits.js
node frequency.js
node branches.js
node branch-example.js
~~~

* [verify.js](verify.js) checks the small-degree mass comparisons, the bounds on node positions, the scale table and all fifteen Bernstein tests in the proof. [Expected output](arithmetic.txt)
* [digits.js](digits.js) independently brackets the normalizing frequency, both extreme nodes and the span for two through ten sites. It uses integer interval arithmetic with directed rounding. [Expected output with forty decimal places](digits.txt)
* [queries.tsv](queries.tsv) and [results.tsv](results.tsv) record the follow-up search. The [additional registers](search/) document the broader screen and the search on quadrature. [The comparison](priority.md) documents additional primary sources and access limits.

The proof of the general theorem is in the manuscript. The scripts check finite inequalities. They do not formally verify the mathematical argument. The numerical table does not enter the proof. The LaTeX source uses standard packages and can be typeset with two passes of pdfLaTeX. The Markdown version is provided for direct reading.

[Other resetting research](https://github.com/alistairprice1985-hub/optimal-resetting-research/tree/main)
