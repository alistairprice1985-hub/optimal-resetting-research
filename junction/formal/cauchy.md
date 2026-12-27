# The two permanent kernels

The modules use Lean 4.28.0 and Std. In this directory run

```sh
export LEAN_PATH=.:../../restart
for f in Cauchy CauchyCancel CauchyPositive CauchyGrowth CauchyComplex CauchyPrimitive CauchyPartial CauchyTests CauchyScore
do
  lean -j 2 -o "$f.olean" "$f.lean" || exit 1
done
```

The compiled `#print axioms` outputs for the main results list only `propext`, `Classical.choice` and `Quot.sound`.

## Statements

- `Cauchy.permanent_identity` in `CauchyScore` is the omitted-column identity over a field. Distinguish column \(x\) from the others \(X\). Put \(P(z)=\prod_b(z+b)\) and use one row \(1/(x+b)\) per root parameter and any number of constant rows. With \(p_x\) the permanent on \(X\) and \(p_y\) on \(x::(X\setminus y)\), the theorem proves
  \[
    \sum_{y\in X}\frac{p_x-p_y}{x-y}=p_x\frac{P'(x)}{P(x)}.
  \]
  It assumes \(x\notin X\) and nonzero entry denominators. The elements of \(X\) can repeat. The product-rule recursion `prime` defines the formal derivative. Multiplying \(P\) by a nonzero scalar leaves the ratio unchanged.
- `Cauchy.lean` defines `pick`, a sum over *positions* with the selected occurrence deleted. The permanent `per` assigns each column a remaining row by this operation. Every assignment arises by its unique sequence of choices, including separately labeled rows with equal entries. The formalization uses this recursive definition directly. `rows_perm`, `cols_perm`, and `expand_row` prove independence of row and column order and expansion along either axis. The proof uses two double-sum swaps. No library enumeration of bijections is assumed.
- `CauchyCancel` proves `normalized`, the vanishing simple-coefficient bracket after any common scaling. The preliminary `confluent` identity uses a regular divided difference for coincident nodes. `Cauchy.real_weights` in `CauchyPositive` proves strict positivity, sum one and the bracket identity at every isolated node over an ordered field, for nonnegative root parameters and positive columns of the right count. The constant row is `none`, and a Cauchy row is `some b`.
- `Cauchy.both` in `CauchyTests` combines the two normalizations, the extra-column weight bound and partial fraction certificates for both kernels. It includes arbitrary multiplicities. `test0` and `test1` use \(P(z)\) without normalization at one. To recover the paper's normalization multiply both by \(1/P(1)\), which preserves `NoSimple` by its scaling rule. The common weight scale is the inverse permanent with an extra constant row. The coefficient omitted at \(w\) is exactly one.
- `CauchyGrowth` and `CauchyComplex` use a field with an abstract modulus valued in an ordered field. The hypotheses in `Ray` are nonnegativity, the values at zero and one, multiplicativity, the triangle inequality, and properties of the nonnegative real ray including additivity of the modulus there. For complex inputs \(b\ge0\), \(0<x\le1\), \(\Re w\ge0\), \(|w|\ge1/4\), one has \(|b+w|\ge\max(b,|w|)\) by squaring. This elementary geometric input and the lower bound on \(|w|\) are supplied as `Ray.Anchor`. Consequently \(b+x\le5|b+w|\). Expanding at the extra row and comparing one changed column gives \(|\gamma_i|\le5k|\omega_i|\), slightly improving the factor six. The modules do not construct the complex numbers or instantiate their modulus.

## Repeated nodes without perturbation

There is a direct algebraic route to the cluster argument. It applies to both tests, using \(w\) as one more column for the second. Let \(K(B,n;X)\) be the unnormalized kernel for root parameters \(B\), \(n\) constant rows and columns \(X\). For each position \(x\) let \(X_x\) remove that position. Expansion in a root row gives
\[
 K(b::B,n;X)=K(B,n+1;X)
          +\sum_{x\in X}\frac{K(B,n;X_x)}{b+x}.
\]
Indeed the factor from this row, its root and its column denominator is
\[
 \frac{z+b}{(b+x)(z-x)}=\frac1{z-x}+\frac1{b+x}.
\]
This is `Cauchy.lower`, with the internal `kernel` using the opposite overall sign. With no roots, the minors are all equal. The kernel then equals a scalar times the derivative of \(R_X=\prod_{x\in X}(z-x)^{-1}\). Induction now gives a rational primitive. `Cauchy.repeated` in `CauchyPrimitive` certifies this by the differentiation rules for sums, products and reciprocal linear functions.

For an independent explicit form, `Cauchy.no_residue` in `CauchyPartial` proves membership in `NoSimple`, the finite linear span off the nodes of \((z-x)^{-j}\) for \(j\ge2\) only. For two distinct occurrences \(x\ne y\) use
\[
 R'_{x::y::X}=\frac{R'_{x::X}-R'_{y::X}}{x-y}.
\]
When all occurrences coincide the derivative is a single higher power times a scalar. The same root expansion finishes the proof. The proof does not divide by a zero node separation and uses no contour limit.

These are algebraic identities on the complement of the given nodes. The inference to analytic residues for complex rational functions, multiplication by a holomorphic function with specified stationary orders, contour integration, spectral estimates and the full tree theorem lie outside these modules.
