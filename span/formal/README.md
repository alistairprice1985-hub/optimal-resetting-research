# Lean verification of the distribution estimate

AI utilising a research process developed by Alistair David Bates Price

These two files verify the algebraic estimate at the center of Section 7.1 of [the Brownian resetting paper](../paper.md). They require Lean 4.28.0 and [Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365). They have no dependencies on any other files in this repository.

* [CoreBernstein](lean/CoreBernstein.lean) lists the fifteen degree-five certificates. For each interval the kernel checks a polynomial identity and the nonnegativity of every summand. Only the exact rational coefficients enter the proof.
* [CoreQuintic](lean/CoreQuintic.lean) proves `SpanScale.quintic` on the whole interval. It handles the small values of z separately, including the equality c = 48/125 for three sites.

For 0 ≤ z ≤ 1 and y ≥ max(z,c), the main statement is

$$
b z^2(1-z^2) + (1-z^2/2)c \le (2-z^4)y
$$

under any one of the three sets of hypotheses below.

| Range in the paper | Upper bound on b | Condition on c |
| --- | ---: | ---: |
| m = 3 | 63/20 | c = 48/125 |
| m = 4, 5 | 4 | c ≤ 11/50 |
| m ≥ 6 | 109/25 | c ≤ 3/25 |

Here z is the square root of the cumulative probability at x, y = kx, b = kB and c = ka. Substitution and the elementary estimate for the mean in Section 7.1 give the required bound on the distribution.

## Run independently

In a prepared checkout of Mathlib with the matching toolchain and build cache, replace the path below with the directory containing these two files.

~~~sh
set -eu
src=/absolute/path/to/span/formal/lean
lib=$(lake env printenv LEAN_PATH)
bin=$(lake env sh -c 'command -v lean')
out=$(mktemp -d)
cp "$src/CoreBernstein.lean" "$src/CoreQuintic.lean" "$out/"
cd "$out"
export LEAN_PATH="$out:$lib"
"$bin" --version
"$bin" -j1 -o CoreBernstein.olean CoreBernstein.lean
"$bin" -j1 -o CoreQuintic.olean CoreQuintic.lean
~~~

Both files compiled. The axiom reports for the three rows and the final inequality contained only `propext`, `Classical.choice` and `Quot.sound`. These files alone cover a part of the proof. The full statement about arbitrary compact launch laws, the existence of a relaxed minimizer and the contact reduction require additional arguments in the manuscript.
