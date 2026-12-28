# Lean proofs for the finite Brownian resetting comparison

AI utilising a research process developed by Alistair David Bates Price

27 December 2026 · Unrefereed verification supplement for [The Least Spatial Span for Multiple Optimal Brownian Resetting Rates](https://www.alphaxiv.org/abs/2612.brownian-resetting-optimal-rates).

## What is proved

The [entry point](lean/CoreComparison.lean) imports exactly the other 122 Lean sources in this package, directly or indirectly. The main conclusion is a comparison between **finite** layouts. A balanced layout with the specified two contacts has a larger spatial span than a layout of the same size with one flat optimum.

The underlying [model](lean/GapLayout.lean) is a probability law with exactly $m$ distinct positive launch distances. For the square root $q>0$ of the reset rate it defines

$$
F(q)=\sum_i p_i e^{-q x_i},\qquad T(q)=\frac{1-F(q)}{q^2 F(q)}.
$$

The stochastic interpretation of this formula is an input. Put $a=\min x_i$ and $B=\max x_i$. Normalize the fast contact to $q=1$. The slower contact is $0<s<1$. They have a common level and orders at least $2$ and $2m-2$, respectively, in increasing order of $q$.

| Declaration | Scope |
| --- | --- |
| [flatExistence](lean/GapTheorem.lean) | For every $m\ge2$, constructs a law with a unique positive global minimizer at one and exact order $2m$. Includes a bound on its span in terms of Laguerre roots. |
| [Layout.minimizerCount](lean/GapMinima.lean) | Bounds the number of distinct positive minimizers by the number of sites. |
| [Layout.completeCDF](lean/CoreTailComplete.lean) | Gives the distribution inequality for competing finite laws under the indicated hypotheses on endpoints, span and flatness at the fast minimum. |
| [Layout.Pair.strictComparison](lean/CoreComparison.lean) | Assuming the pair's span is no larger than that of every normalized flat comparator, constructs the unique endpoint interpolation test and proves the stated strictly positive lower bound on its weighted derivative. |
| [Layout.Pair.worseThanFlat](lean/CoreComparison.lean) | Assuming the two contacts, endpoint constraints, test interpolation and zero balance, constructs a strictly smaller-span flat law with a unique global minimizer. |

See the definitions of [Pair](lean/CoreIntegralProbe.lean), [Edges, Interpolates and variation](lean/CoreIntegralMain.lean), and [BeatsFlat](lean/CoreTailLink.lean). The [Laguerre guide](lean/GapGuide.md) describes the construction. The earlier [Bernstein](lean/CoreBernstein.lean) and [quintic](lean/CoreQuintic.lean) proofs are included unchanged.

## Claims that remain analytic

The finite comparison assumes the listed contact and balance conditions. It does not derive the classification of limiting minimizers or their stationarity. Other steps outside this formalization include splitting a flat contact into distinct optima, compression with varying exponents, the full compact-law reduction, convergence of minimizing sequences and smooth approximation. The [separate monotonicity argument](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/730d957bb2ae0b6fad1342826eadecd10c27b5c8/span/branches.md) and its general fixed-interior-contact extension remain written proofs. For attribution see the [prior-work comparison](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/f187f78307b84053a947db34318930abb6958af1/span/priority.md).

## Reproduction

The verification uses Python 3.10 or newer, Lean 4.28.0 and a built copy of [Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) with its dependencies. Include all imported modules, in particular `Mathlib.Analysis.Real.Pi.Bounds`. No verification script fetches dependencies.

Run from this directory on Linux with the toolchain on PATH. When using elan, run `export LEAN="$(elan which lean)"` here first so that the scripts use the selected compiler even when they change directories. Set `MATHLIB_DIR` to your local Mathlib checkout.

~~~sh
sha256sum -c SHA256SUMS
export MATHLIB_DIR=/absolute/path/to/mathlib4
work=$(mktemp -d)
python3 -B verify.py --work "$work/objects"
python3 -B audit/replay.py "$work/objects"
~~~

The [build script](verify.py) needs a new directory for the objects. It checks the import graph, compiles all project modules in dependency order and runs the [axiom audit](audit/CheckAxioms.lean.in). Omit `--work` for a temporary build if separate replay is unnecessary. When a Mathlib build is split across directories, `EXTRA_MATHLIB_PATH` accepts additional colon-separated directories built from the same revision.

The [replay script](audit/replay.py) checks the source and object hashes against the build records. It then runs `leanchecker --verbose` on each module individually. Add `--jobs 2` to check two modules at a time. Each check replays the module’s declarations against its imports. It uses the installed Lean kernel and trusts the imported libraries. The optional `LEAN_REPLAY=1 python3 -B verify.py` also replays imported declarations from an empty environment and requires substantially more resources.

## Verification record

On 28 December 2026 UTC we completed a clean build of all 123 project modules, starting from an empty directory for the project objects. The [compiler and axiom log](audit/verification.txt) contains 167 individual reports. The aggregate audit checked 1,381 local declaration entries, including 1,143 theorem entries. These totals include generated declarations. The only axiom dependencies found were `propext`, `Quot.sound` and `Classical.choice`.

The [per-module kernel replay](audit/kernel.txt) passed for the same 123 objects. Each `OK` line in the compiler log and each `PASS` line in the replay log gives the module name, source SHA-256 and object SHA-256. Object hashes can vary across installations. These checks cover the formal statements and do not establish the remaining analytic steps or historical priority.
