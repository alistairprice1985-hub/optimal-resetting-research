# From spatial equations to the reflecting response

The coordinate starts at the junction and increases toward the reflecting tip. For the response, solve $u''=rwu$ with $u(0)=1$ and $u'(L)=0$. The transfer law is $-u'(0)=r\rho(r)$, where $\rho(r)=\int_0^L w u$. It makes sense even at zero by the integral on the right.

There are two implementations. The files beginning with `Phys` use classical derivatives and quadratic Taylor remainders. The files beginning with `Reg` use integral identities on subintervals to include jumps in $w$.

* [RegLinear](RegLinear.lean) specifies a regulated density bounded below by one. [RegLimits](RegLimits.lean) and [RegSided](RegSided.lean) relate the assumptions to one-sided limits.
* [RegPair](RegPair.lean) and [RegResolve](RegResolve.lean) develop the two fundamental solutions and the reflecting boundary problem. [RegModel](RegModel.lean) derives the response. The integral positivity argument uses the weighted inner product and the positive Green operator.
* [RegTree](RegTree.lean) defines the spatial problem and its affine transformations. [RegGlue](RegGlue.lean) joins the two arms and the path to produce a single scalar mean.
* [RegOccDomain](RegOccDomain.lean) and [RegOccTest](RegOccTest.lean) specify the stopped generator. [RegOccCutoff](RegOccCutoff.lean) identifies the spatial solution with the survival-integral mean and proves the uniqueness criterion. This last identification quantifies over laws satisfying the stopped identities.

The [classical derivative formulation](angle.md) has additional path-sensitive criteria. A separate [mixture argument](mix.md) describes which arm inequalities follow from positive spectral weights alone.

