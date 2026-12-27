# Nonnegative path series and the short-arm criterion

AI utilising a research process developed by Alistair David Bates Price.

The six `Taylor*.lean` files use Lean 4.28, Std and project modules only. Their namespace is `Short.Taylor`. All derivatives, sign and slope properties of the resulting path jets are conclusions. The inputs are coefficient conditions on nonnegative series and the completeness property `Upper.CompleteUnit R` on a linearly ordered field.

## Interfaces

* `Entire a` means that each $a_i$ is nonnegative and for every $r\ge0$ the partial sums of $\sum_i a_i r^i$ have some upper bound. `Represents a A` specifies $A(r)$ as their least upper bound at each such rate, using `High.Sum`. The choice of extension to other rates is immaterial.
* `Entire.realize` produces a second jet family `X` with `Realizes a X`. This entails `Short.Curve X`, representations of all three components by the original and first two differentiated series, signs at every nonnegative rate, and the exact initial value and slope.
* `pathFactor` takes $a_0\le12a_1$ and yields `Short.PathFactor`. The zero series is permitted. `pathMean` takes $1\le24a_1$ and $a_2>0$ and yields `Short.PathMean`, including global growth and strict curvature.
* `offsetMean` takes the full path cosine coefficients $C$ with $C_0=1$, $24 C_2\ge1$, $C_3>0$. The shifted coefficients $P_i=C_{i+1}$ are proved to satisfy `Entire`. The resulting path mean obeys $C(r)=1+rP(r)$ on the whole nonnegative axis.
* `pathProducts` takes $b+c=1$, $b\ge0$, $c>0$, and five series in order $C_b,S_b,D_b,C_c,S_c$. Their initial coefficients are $1,b,1,1,c$, respectively. For each piece of length $l$ it suffices that $l^2 a_0\le6a_1$. The resulting factors $S=S_bC_c+D_b S_c$, $V=C_b S_c$, $W=S_b S_c$ all satisfy `Short.PathFactor`, with $S,V$ strictly positive, including at $b=0$.
* `fromSeries` in `TaylorCriterion.lean` combines this proof with `MixInitial`, `Short.threshold` and `Short.reversed` to obtain `Short.Unimodal` for both orderings of the two arms. The shorter arm has total spectral weight $m>0$ and first spectral moment $H$. The scalar geometric inputs are $K>0$, $9KL^2\le2$ and $3KH\le3Km^2 L-2m^3$. The other arm may be absent. This version imposes no derivative assumptions on either arm or any path series.

## Proof details

For $d_n(r)=(r^n)'$ the monomial recurrence gives $0\le d_n(r)\le(r+1)^n$. Hence derivative partial sums converge by comparison with the value series one unit further out. For $r\ge0$, $r+h\ge0$, $h\le1$, a second induction gives
$$
 0\le (r+h)^n-r^n-hd_n(r)\le h^2(r+2)^n .
$$
The error at step $n+1$ equals $(r+h)$ times the preceding error plus $h^2d_n(r)$. Summing by least-upper-bound comparisons and `High.transferSum` gives the corresponding error bounded by $h^2 A(r+2)$. Dividing the error by $h^2$ away from zero and assigning a bounded value at zero supplies the remainder for `Short.D.ofJet`. Repeating for the derivative series proves the second derivative. The path products use $2(b^2+c^2)\ge1$ and the ordinary jet product rule.

## Checking and scope

After the project prerequisites, in particular `ShortJet`, `ShortUnique`, and the `Mix*` modules in [mix.md](mix.md), run in this directory

```sh
for name in TaylorBase TaylorDiff Taylor TaylorOffset TaylorPath TaylorCriterion
do
  LEAN_PATH=.:../../restart lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

The printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The link from the physical boundary problem to these series and spectral inputs is separate. The proof assumes the path coefficients and their initial bounds, and the geometric inequality relating short-arm mass and first moment. It does not derive those inputs from the spatial speed function.
