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

Use Python 3.10 or newer, Lean 4.28.0 and a built copy of [Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) with its dependencies. Ensure all imported Mathlib modules, including Mathlib.Analysis.Real.Pi.Bounds, are available. The verification script itself performs no downloads.

Run these commands on Linux from the extracted directory with the matching Lean compiler on PATH. Set MATHLIB_DIR to your own Mathlib checkout.

~~~sh
sha256sum -c SHA256SUMS
export MATHLIB_DIR=/absolute/path/to/mathlib4
python3 -B verify.py
~~~

The default command compiles project sources in dependency order in a temporary directory. It imports the root module, checks that the expected local declarations are present in the Lean environment and collects their axiom dependencies. See [the audit code](audit/CheckAxioms.lean.in) and [recorded result](audit/verification.txt). Each OK line lists a module, its source SHA-256 and the build's object SHA-256. The object hashes can vary between environments.

The recorded run used incremental verification. The verifier rebuilt changed modules and reused existing objects only when their source, dependency hashes and object hashes matched its build records. The audit ran on the resulting 123-module set. It did not perform a separate full kernel replay. For an optional fresh kernel replay including imports use `LEAN_REPLAY=1 python3 -B verify.py`. This can be substantially more resource intensive.
