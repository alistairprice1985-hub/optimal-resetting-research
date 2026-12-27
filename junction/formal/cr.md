# From the Green equation to coexistence

`Cr.threshold` specializes the exact rational certificate from `Coexist` to a transfer built from two integral equations. Under the analytic hypotheses below, it proves that at some strictly interior band position the right derivative at zero is strictly positive and the global minimum is shared by zero and at least one positive rate. It includes both strict bounds on the sample value of $K L^2$, between $2/9$ and $2/9 + 10^{-12}$. It makes no assertion about the number of tied positive rates. `Cr.transfer` is the version for any certified parameters.

The objective in the theorem is
`P + S u + (S + r W u/2) v/2` with `W = 2P`. Here `u` and `v` are the unnormalized integrals of the two string solutions. The equality to the model used by `Coexist.coexist` holds on the physical domain, including rate zero. No spectral decomposition, regularity in band position of the solution, moment inequalities, response Taylor expansions, or curvature signs are input assumptions.

## Files and reproduction

After compiling `Coexist.olean` as in [coexist.md](coexist.md), run from this directory with Lean 4.28.0 on PATH.

```sh
export LEAN_PATH=.:../../restart
for f in CrGreen CrArc CrRegular CrLaw CrString CrSpatial CrUniform CrShort CrPath CrTransfer
do
  lean -j 2 -o "$f.olean" "$f.lean" || exit 1
done
```

- `CrGreen` tests the weak equation against arbitrary vectors. Positivity of the form with kernel $I+rG$ yields the Jensen lower bound by completing a square. Iteration through two powers of the operator gives the second divided difference exactly.
- `CrArc` and `CrRegular` compare two equations on a common test space. Moving the two Green factors by self-adjointness gives a resolvent identity that controls the second divided difference even at rate zero.
- `CrLaw` and `CrString` derive the operator estimates and weak equation from positive integration, unit-speed displacement bounds on positions and a pointwise Green equation.
- `CrSpatial` identifies the moments as the first two normalized integrals of $Z=G1$. Mixture weights and support control on the long string give `LongData`.
- `CrUniform` and `CrShort` evaluate the short-string first moment by splitting both integrals into two components. The proof checks the cubic expression used in the certificate and constructs `ShortData`.
- `CrPath` verifies the path inequalities and jets from nonnegative continuous series tails. `CrTransfer` constructs the full `Model` and moves the conclusion back to the integrated objective.

## Remaining analysis outside Lean

An intended interpretation takes the complete ordered field of real numbers, with `CompleteUnit` as in the earlier transition proof. Use a uniform label $t$ on the unit interval and two copies tagged by a Boolean. For the short arm map these copies to $a t$ and $a+3a t$, with masses $a,3aK$. For the long arm use $t$ and $y+\tau t$, with masses $1,(K-1)\tau$, where $\tau$ is the band width. Only support and displacement constraints are needed on the long arm. The two component masses are divided by their sum when defining the normalized law. Unit-uniform first and second moments and the identity $E\min(t,U)=t-t^2/2$ are inputs.

For total mass $m$, normalized law $I$ and positions $X$, use the continuous functions on the two tagged intervals, $B(f,g)=m I(fg)$, and
$G f(t)=m I_s[\min(X(t),X(s)) f(s)]$.
Bilinearity, symmetry, positivity and self-adjointness are required. The last Green positivity assumption follows analytically by writing $B(f,Gf)$ as the integral over $x$ of the square of $m I[f 1_{X\ge x}]$. The proof assumes a solution $0\le f\le1$ to $f+rGf=1$ at each nonnegative rate and position. For the physical string this is the twice-integrated equation with value one at the attachment and derivative zero at the reflecting end. These integration facts, boundary-value existence and maximum principle remain external.

The path inputs are nonnegative continuous tails $\sum_{j\ge0} r^j/(2j+8)!$ and $\sum_{j\ge0} r^j/(2j+7)!$, giving $P=(\cosh\sqrt r-1)/r$, $S=\sinh\sqrt r/\sqrt r$ by Taylor expansion. Lean allows any such nonnegative continuous functions in their place. The analytic identities, the stochastic derivation of the transfer formula and the actual construction of the two real integral spaces are outside this verification. Thus the Lean endpoint is conditional on concrete analytic data.
