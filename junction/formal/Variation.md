# Variation in the coefficient ratios of an entire quotient

All statements here refer to the namespace Variation. The final results use
Lean 4.28 with Std, the ordered-field framework of Upper and its CompleteUnit
assumption. No Wronskian or Descartes theorem is assumed.

## Interface

VariationBase defines Data a c b v A C B f. The numerator has two nonnegative
entire series $A-C$ so individual numerator coefficients need not be
nonnegative. The denominator series $B$ has **strictly positive** coefficients
$b_i$. At positive arguments $fB=A-C$. The coefficient identity is
$a_i-c_i=v_i b_i$. For each $i\ge1$ the sole shape requirement is
$$v_i\le v_{i+1}\ \Longrightarrow\ v_{i+1}<v_{i+2}.$$
The coefficient at index zero is unrestricted.

* VariationFinal exports Data.localUnique, at most one strictly positive
  Prism.LocalMinimum, and Data.globalUnique, the corresponding pointwise
  claim for minimizers on the open positive axis. These need no external
  differentiability information.
* Data.count bounds the number of positive stationary rates by two,
  including multiplicities. Data.level bounds contacts with any horizontal
  level by three including multiplicities. The supplied Moments.Ladder must
  represent the same positive-axis function. It gives signed factorially
  normalized derivatives as in Arbor.Medium.meanTable. For level contacts
  use Variation.contact m u, which subtracts u in row zero only.
* VariationEndpoint exports Data.countWithOrigin, allowing k equalities
  $v_i=v_{i+1}$ for $0\le i<k$. The number of positive stationary roots
  plus k is at most two. The theorem counts the formal initial coefficient
  equalities, not derivatives of an arbitrary assignment of $f(0)$. For the
  analytic extension these are exactly the condition that $f-v_0$ has no
  terms of orders 1 through k, by multiplication by B with $b_0>0$.

The unit-speed transfer calculation and the polynomial proof of the
increment hypothesis are separate inputs. If both reflecting arms vanish
the denominator loses strict coefficient positivity and that case must
be treated directly.

## Derivation

Write $X_i=(A-C)^{(i)}$, $Y_i=B^{(i)}$ and
$$E_i=X_{i+1}Y_i/Y_{i+1}-X_i.$$
Termwise differentiation is justified by Short.Taylor. In particular
$E_i(0)=(v_{i+1}-v_i)Y_i(0)$, and direct differentiation gives
$$
 E_i'=\frac{Y_iY_{i+2}}{Y_{i+1}^2}E_{i+1},
 \qquad f'=\frac{Y_1}{Y_0^2}E_0.
$$
All factors on the right are strictly positive on the relevant domain.

When the tail starting at i is monotone, strictly at its first step,
$E_i$ has the corresponding strict sign at positive arguments. To see
this, put $w_j=(j+i)! b_{j+i} r^j/j!$. The determinant
$r(X_{i+1}Y_i-X_iY_{i+1})$ is the limit of partial determinants with
pairwise contributions $(k-j)(v_{i+k}-v_{i+j})w_k w_j$ for $j<k$.
The proof lower-bounds each signed determinant by its two-term version
and passes to the limit via Correct.Lim. This avoids any interchange
of infinite sums.

For every $i\ge1$ one has the implication
$$
 E_i(x)\ge0,\ x>0
 \ \Longrightarrow\ E_{i+1}(x)>0\ \text{and}\ E_i(y)>0\ (y>x).
$$
If there is no strict increase the tail is strictly decreasing by the
increment hypothesis. Otherwise start at a strict increase, which
propagates forward. For the downward step, when $E_i(0)\le0$ and
$E_{i+1}(x)\le0$, the implication at $i+1$ forces strict negativity
throughout $(0,x)$, so $E_i(x)<0$. If instead $E_i(x)\ge0$, then
$E_{i+1}$ is strictly positive from x onward and $E_i$ increases.

Two distinct positive zeros $x<y$ of $E_0$ force $E_1(x)<0<E_1(y)$
by Rolle. A stationary root of multiplicity two forces $E_0=E_1=0$
there, and multiplicity three would force $E_2=0$ too, impossible.
For the multiplicity link the formal proof differentiates $fY_0=X_0$
through order three. At two separated stationary points the first cannot
be a local minimum since $E_1<0$ on its left forces $E_0>0$ there.
Rolle applied to the level-shifted derivative table gives the level bound.
