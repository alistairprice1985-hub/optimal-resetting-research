# Verified fixed-split and path-dependent uniqueness criteria

AI utilising a research process developed by Alistair David Bates Price.

All results are in `Short.Angle`. The spatial mean, regularity class, completeness hypothesis, and conclusion `Unimodal` are as in `TreeTheorem.lean`. Both reflecting segments have positive length, with potentially different bounds $K_i$. The derivative is taken with respect to reset rate.

* `cutoff` in `AngleTree` proves the physical theorem when either $9K_i L_i^2\le4(b^2+c^2)$, with $b\ge0$, $c>0$ and $b+c=1$. This includes equality.
* `variableCutoff` in `AngleAdaptive` strengthens the bound for $b,c>0$ to $3 K_i L_i^2\le 8\alpha$, where $\alpha=W'(0)/W(0)$ for the actual path. The statement uses ordinary spatial integrals and clears denominators. Writing $J_w(t)=\int_0^t(t-x)x w(x)\,dx$ and $w_b(x)=w(b+x)$ gives
$$
 W(0)=bc,\qquad W'(0)=c J_w(b)+b J_{w_b}(c)=\texttt{weight}\;w\;b\;c.
$$
* `adaptive` also accepts the measured condition $H_i\le\alpha m_i$ on either segment, where $m_i$ is the total speed mass and $H_i$ the integrated square of the tail mass. This is the initial response ratio $-\rho_i'(0)/\rho_i(0)\le\alpha$.
* `center` in `AngleCenter` removes the length and contrast restriction at $b=0$. Here the two responses multiply the same path factor and contribute two nonnegative squares to the integrating-factor calculation.

## Why the extra factor works

For a positive parameter $q$, the three path factors $F=S,V,W$ need only satisfy $F(0)\le qF'(0)$ and the selected arm must have $x(0)+qx'(0)\ge0$. Convexity propagates the path bound to $F\le(q+r)F'$. The response moment inequality propagates the short-arm bound to $x+(q+r)x'\ge0$. Consequently $(Fx)'\ge0$ and $(rx)'\ge0$. `AngleLocal` proves the required positive twist using these signs. `AngleCriterion` combines it with the existing global minimum and derivative estimates. The mass estimate uses $3qKL^2\le8$.

`AngleSlope` identifies all three derivatives at zero via the Volterra series, using the one-sided minimum condition on both signs of a difference to identify equal derivatives. `AngleKernel` uses the first coefficient bounds and takes $q=6/(b^2+c^2)$. Its certificate parameter is **six times** the parameter $a$ in the short-segment section of the manuscript.

`AngleVariable` proves that the initial logarithmic slope of $W$ is the smallest of the three. For $V$, compare $J_w(b)$ with $b\int_0^b(b-x)w(x)\,dx$. For $S$, compare $bcJ_w(b+t)$ against
$$
 c(b+t)J_w(b)+bJ_{w_b}(t),\qquad 0\le t\le c.
$$
The values coincide at zero. Convexity gives the initial derivative ordering, and the second derivative gap is $b^2(c-t)w(b+t)\ge0$. This proves $W'(0)\le bcS'(0)$ and permits $q=bc/W'(0)$. The fixed-split guarantee follows also from $\alpha\ge(b^2+c^2)/6$.

## Scope and checking

The Lean proof establishes sufficiency. The counterexample construction above the fixed-split threshold in the manuscript is separate. No claim of optimality for each individual heterogeneous path is made. The physical formulation is the spatial Poisson problem, with regular speeds as in [vol.md](vol.md). Its stochastic interpretation and any extension to discontinuous reflecting speeds are outside these files.

After building `TreeTheorem`, run in this directory

```sh
for name in AngleLocal AngleCriterion AngleSlope AngleKernel AngleTree AngleVariable AngleAdaptive AngleCenter
do
  LEAN_PATH=.:../../restart lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

The principal theorem dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.
