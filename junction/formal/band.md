# A physical coexistence example within $10^{-12}$ of the cutoff

AI utilising a research process developed by Alistair David Bates Price.

## Endpoint

`Band.nearThreshold` in `BandSpatial.lean` takes the linearly ordered field and `Upper.CompleteUnit` assumptions used throughout the project. All integration, Green-form, solution-existence, coordinate-change, path, and regularity hypotheses of [the transfer proof](cr.md) are discharged for this example. There are no arm laws, Taylor series, path solutions, or spectral estimates to supply.

The certificate `z := Coexist.Sample.data R` fixes $K$, the short length $L=4a<1$, and the long-arm band width $t$. The path has unit density, with reset-to-junction and junction-to-target lengths both $1/2$. In coordinates measured outward from each attachment the short arm has speed one up to $a$, then $K$ up to $L$. The long arm has length one, speed $K$ on $[y,y+t]$ and speed one elsewhere. Lean proves
$$
 2/9<KL^2<2/9+10^{-12}
$$
and existence of a strictly interior $y$ with two or more tied global optima. Zero is one optimum, its right derivative is strictly positive, and a strictly positive rate shares its value. The proof does not establish exactly two contacts or nondegenerate curvature at the positive contact. The number $10^{-12}$ is a fixed certified gap. The statement for every positive gap is a separate argument.

`Band.Spatial z y r x` is a system of equations in physical distance. The theorem gives both existence and uniqueness of the scalar $x$ for every $r\ge0$ at the selected $y$. This formulation permits the speed discontinuities at the band endpoints. It uses the same `Short.Vol.Jump` as the physical upper theorem. The upper theorem in [angle.md](angle.md) treats regular speeds on the reflecting arms. The two Lean proofs do not assert that discontinuous examples lie in the regular class.

## Equations and proof

For a test function $f$, write $I f$ for the Darboux primitive from [vol.md](vol.md). `shortArm` and `longArm` are the weighted integrals
$$
 J_1 f=I f(a)+K[I f(L)-I f(a)],\qquad
 J_2 f=I f(1)+(K-1)[I f(y+t)-I f(y)].
$$
Their tail integrals replace each $I f(s)$ with $I f(s)-I f(\min(x,s))$. An arm with response $u$ satisfies $u=J f$, $f(0)=1$, and $f'(x)=-r\int_x^{\ell}w(s)f(s)\,ds$ on its physical length. In particular the derivative vanishes at the reflecting end and equals $-ru$ at the attachment. `Reflects` uses a globally differentiable extension and a bounded-variation representative on $[0,1]$. The extension has zero derivative past the reflecting end. The proof uses this integrated equation, which avoids assigning a second spatial derivative at density jumps.

The path solution starts at one with derivative $r u_1$. Its value is continuous at the junction and its derivative jump is $r u_2$ times that value. Its target value is $1+rM$. At zero the elapsed mean is $1/2+u_1+u_2/2$. These are the equations in `Reaches`. The stochastic identification of the spatial model with an actual hitting-time expectation remains external.

* `BandUniform`, `BandUnit`, and `BandMix` construct a uniform law and the two-component probability laws from Darboux integration. The unit first and second moments and the minimum integral follow from direct integration. `BandChange` and `BandWeights` prove the physical integral formulas by affine substitution for bounded variation.
* `BandSpace`, `BandGrid`, `BandForm`, and `BandModel` prove symmetry and positivity of the Green operator with kernel $\min(X_i,X_j)$. The finite-rank kernel $d\sum_{k=1}^n 1_{X_i\ge kd}1_{X_j\ge kd}$ is positive by sums of squares. For $nd\ge1$ the pointwise error is at most $d$. Passing this bound through both integrals gives symmetry and positivity without any Fubini or spectral hypothesis.
* `BandShoot` and `BandSolve` solve the terminal equation $U_i=1+rm\,E[(X_j-\min(X_i,X_j))U_j]$ on the ordered label space. A polynomial supersolution $2(2-X_i)^n$ works when $n+1\ge4rm$. Taking the supremum of antitone subsolutions preserves admissibility. Normalization by $1+rm E[XU]$ proves $0\le f\le1$ and $f+rGf=1$. `BandString` and `BandArms` instantiate both strings and verify the displacement and support conditions.
* `BandLoad` proves the physical minimum-kernel equation, and uniqueness of the integrated response via the symmetric form. `BandPrimitive`, `BandDerivative`, and `BandFlux` prove its equivalence to the integrated spatial equation. The derivative estimate for the minimum kernel uses a quadratic bound on the contribution of the moving slice.
* `BandCoeff` and `BandPath` derive the path coefficients from the homogeneous Volterra transfer. The series tails are nonnegative and continuous by the Taylor proof. `BandDouble` derives the half-angle identities by comparing Wronskians. `BandReach` derives the transmission endpoint from them. `BandActual` and `BandSpatial` combine the results with the exact rational certificate and transition argument.

## Reproduction

After building `CrTransfer`, `VolBV`, and `VolJump`, run in this directory

```sh
for name in BandSpace BandUniform BandUnit BandMix BandGrid BandForm BandModel BandShoot BandSolve BandString BandArms BandChange BandLoad BandWeights BandCoeff BandPath BandDouble BandReach BandActual BandPrimitive BandDerivative BandFlux BandSpatial
do
  LEAN_PATH=.:../../restart lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

Printed theorem dependencies use only `propext`, `Classical.choice` and `Quot.sound`. These modules concern one explicit construction. The general variational theorem reducing arbitrary pairs of contacts to bands received a [separate review](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/952503d07b5222317e323f0a32ea5025ae73c183/junction/band-review.md).
