# Physical Volterra transfers and the Y path

AI utilising a research process developed by Alistair David Bates Price.

The namespace is `Short.Vol`. The existence results require a linearly ordered field with the least-upper-bound property `Upper.CompleteUnit R`. They do not require a supplied integral operator, solutions of an ODE, spatial coefficient estimates, path power series, or rate derivatives.

## Interfaces

* `Speed L w` requires `Regular w` and $w(x)\ge 1$ for $0\le x\le L$. Here `Regular` means that `Short.D w g` holds for some $g$. This uses a first derivative and locally bounded quadratic Taylor remainders on the nonnegative axis. A smooth extension of a smooth heterogeneous speed is a typical example. The proof obtains a finite upper bound on the compact segment.
* `transferExists hc hl s` in `VolExist` takes completeness, $0\le L$, and `s : Speed L w`. It yields $C,S$ satisfying `Transfer L w C S`. At every $r\ge 0$ both solve $y''=rwy$ on $[0,L]$ with initial data $(1,0)$ and $(0,1)$ respectively. Both spatial derivatives have global extensions on $x\ge0$. The differential equation is asserted on the segment only. For $L>0$, `pairExists hc hl s` returns the same transfer and `Pair (kernel hc s) C S`, which includes both integral equations, boundedness and nonnegativity.
* In `VolIdentity`, `Solution.first hc s q hr` gives derivative functions $g,h$ with $D(U(r))=g$, $Dg=h$ and $g(x)=b+rI(wU(r))(x)$, $h(x)=rw(x)U(r,x)$ on the segment for initial slope $b$. For example take `q := t.cos` and `s := t.speed` from a transfer. `Transfer.unique` proves uniqueness of the two values on a positive-length segment. In `VolTrace`, `Trace.agree` compares arbitrary solutions and their derivatives using both Wronskians.
* `physicalExists hc s hb hl unit` takes `s : Speed 1 w`, $b\ge0$, $c>0$, and $b+c=1$. It returns $C,S,A,B,P,T,V,W$ with the full transfer $C,S$, the suffix transfer $A,B$ for $w(b+x)$, and `Matches b c C S B P T V W`. This includes `PathMean P`, `Taylor.Factors T V W`, and identifications $C(r,1)=1+rP$, $T=S(r,1)$, $V=C(r,b)B(r,c)$, $W=S(r,b)B(r,c)$. Products and equalities here refer to jet values. The resulting sign, rate derivative, slope, and growth conclusions are the path inputs to `Short.threshold` and `Short.reversed`.
* `Matches.primitive` and `Matches.formula` in `VolProfile` identify $P=I(I(wC(r)))(1)$ and the whole mean profile including at $r=0$. In particular $P(0)=I(Iw)(1)$ follows from the shifted coefficient series and continuity.
* `VolJump` describes the path after eliminating the two reflecting arms. The path value starts at one, with initial derivative $rm$. At the junction it is continuous and its derivative jumps by $rn$ times the junction value. `jumpExists` constructs the path from the full and suffix pairs. `Jump.unique` proves uniqueness of its terminal value. `Matches.target` proves that for response values $m=X(r)$ and $n=Y(r)$ this terminal value is $1+rM(r)$, where $M$ is the verified jet profile. This argument allows $b=0$.

## Proof methods

The primitive $I$ is the supremum of finite lower Darboux sums. Cutting a partition and adjoining an interval control the difference of primitives. Local Taylor bounds then prove the fundamental theorem for regular inputs. For bounded nonnegative inputs the second primitive is differentiable with derivative equal to the first primitive, even before regularity of the input is known.

For each nonnegative $a,b,r$ the map
$$
 \Phi f(x)=a+b x+rI(I(wf))(x)
$$
is order preserving. If $K$ bounds $w$, choose an integer $n>1+rLK(1+L)$. Derivative comparison gives a supersolution $(1+a+b)(1+x)^{n+1}$. The pointwise supremum of the nonnegative subsolutions bounded by it is a fixed point. Extend that function by zero off the segment. Applying $\Phi$ twice then gives a twice differentiable extension agreeing with the fixed point on the segment. This constructs the fundamental pair without a Picard convergence assumption.

The $i$th coefficient is the $i$th iterate of $f\mapsto I(I(wf))$ applied to the appropriate initial function. A finite expansion with a nonnegative remainder bounds all partial sums. Comparison against the cosine solution at twice the rate bounds the remainder by a fixed constant times $2^{-i}$. Comparison with integrated monomials gives the lower coefficient bounds for all the factors. The [Taylor proofs](taylor.md) then give the derivatives and sign conditions.

## Scope and checks

The modules concern the spatial equations and their exact dependence on rate. The conversion from stochastic exit times to these equations, the reflecting-arm responses, and the realization of the ordered field are separate issues.

With prerequisites including `TaylorPath`, `TaylorOffset`, `DiskPower`, and `MixJet` built, run in this directory

```sh
for name in VolBase VolLimit VolKernel VolPath VolDarboux VolPrimitive VolOp VolPositive VolODE VolBounded VolSuper VolFixed VolExist VolIdentity VolProfile VolTrace VolJump
do
  LEAN_PATH=.:../../restart lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

The printed dependencies of the principal results are confined to `propext`, `Classical.choice` and `Quot.sound`.

## Discontinuous heterogeneous paths

`VolVariation`, `VolStieltjes`, `VolBV` and `VolBVProfile` give a separate version of the path proof allowing bounded variation. Compile these in order after the preceding files and `GeoCompare`. The definition `BVSpeed L w` requires $w\ge1$ on the segment and a control $F$ with
$$
 |w(b)-w(a)|\le F(b)-F(a) \quad(0\le a\le b\le L).
$$
This allows arbitrary upward and downward jumps of finite total variation. The hypothesis is intrinsic to the segment. Increasing speeds can use $F=w$. In general one may take accumulated total variation. The proof includes closure under products and under the Darboux primitive.

The key step for linearity of the integral is a variation estimate. The primitive of $f$ differs on each interval from the left rectangle by at most $(b-a)(F(b)-F(a))$. Thus the cumulative error is controlled by the mesh times total variation. Formally, `patchVariation` proves that a function satisfying $g(a)-g(b)\le (b-a)(F(b)-F(a))$ has $g(0)\le g(L)$ by adding a small multiple of $F$ and applying `Geo.patch`. There is no continuity assumption at jumps. This yields comparison and linearity for signed linear combinations. Existence uses the constant upper speed as a supersolution and monotonicity of the resulting spatial solutions.

`bvPair` gives the Volterra pair at any finite length. `bvPath` yields the full and suffix pairs plus all the path estimates. `bvCriterion` gives unimodality in both arm orderings, the exact rate-zero value, and the endpoint formula for positive rates given the two `Short.Response` hypotheses and a single initial short-arm inequality $X(0)+12X'(0)\ge0$. This extension treats the path via its integral equations. It does not assert twice differentiability in space at jumps or extend the separate reflecting-arm boundary theorem to discontinuous speeds.
