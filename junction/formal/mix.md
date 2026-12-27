# Spectral response for the short-arm uniqueness theorem

AI utilising a research process developed by Alistair David Bates Price.

The namespace is `Short.Mix`. All six Lean files use Std and project modules only, over a linearly ordered field. The countable existence results assume the order-completeness property `Upper.CompleteUnit R` on the unit interval. There is no completeness premise for finite mixtures.

## Statements

* `Mix.lean` proves `exists_response`. Given nonnegative real weights $a_i$ indexed by naturals with partial sums bounded by $m$, and $0\le q_i\le Q$, there is a function $X$ of second jets with `Short.Response X`. At every $r\ge0$ it satisfies
  $$
  X.v=\sum_i\frac{a_i}{1+rq_i},\qquad
  -X.d=\sum_i\frac{a_iq_i}{(1+rq_i)^2},\qquad
  X.dd=\sum_i\frac{2a_iq_i^2}{(1+rq_i)^3}.
  $$
  Here $X.v$ abbreviates $(X\ r).v$, with the same convention for the other components. The sums use `High.Sum`, the least upper bound of initial partial sums. The bound on total mass need not be strict or optimal. Zero weights, zero modes, repeated modes and the identically zero arm are permitted.
* `MixBase.lean` packages the same series as `Has`, using the half second derivative for the last sum. `Data.realize` in `Mix.lean` produces this representation and the full response together. The theorem `response` proves the response directly for any given family satisfying the representation, without a completeness premise.
* `MixFinite.lean` proves `finite_response` for the explicit first $n$ terms, including $n=0$. There are no assumptions on terms outside the given finite range.
* `MixInitial.lean` proves `fromMoments`, exposing the initial value $\sum a_i$ and negative first derivative $\sum a_iq_i$ as equalities for use with the cutoff in `Short.threshold` or `Short.reversed`.

## Proof

`MixBase` dominates the three sums by $m$, $Qm$ and $Q^2m$. Positivity of the quadratic form given by summing weighted squares yields $2(X.d)^2\le X.v\,X.dd$, including zero total mass. Together with the three signs this is `YLow.Tail`.

`MixStep` proves exact single-mode remainder estimates. For $f_i=a_i/(1+rq_i)$, $g_i=a_iq_i/(1+rq_i)^2$ and $j_i=a_iq_i^2/(1+rq_i)^3$,
$$
 0\le f_i(r+h)-f_i(r)+h g_i(r)\le h^2Q^2 f_i(r),
$$
$$
 0\le g_i(r+h)-g_i(r)+2h j_i(r)\le3h^2 Q^2 g_i(r).
$$
Both rates must be nonnegative. The step $h$ may have either sign. `High.transferSum` passes these linear inequalities to the full sums. `MixJet` converts two-sided quadratic bounds into `Short.D` by constructing the bounded remainder and applying `Short.D.ofJet`. Thus the two derivative relations required by `Short.Curve` hold on the whole nonnegative axis, with the endpoint convention used by the project.

## Checking and scope

From this directory, after compiling the project prerequisites including `HighArm`, `CoexistTransition`, `ShortJet` and `ShortUnique`, run

```sh
for name in MixBase MixStep MixJet Mix MixFinite MixInitial
do
  LEAN_PATH=.:../../restart lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

The printed axiom lists for the public theorems contain only `propext`, `Classical.choice` and `Quot.sound`. The proof begins at the spectral series. Identification of the physical diffusion admittance with that series via the compact integral operator and the geometric bound on its first moment are separate steps.
