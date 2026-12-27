import BrouwerInterpolation
import BrouwerQuadratic

/-!
# Finite-dimensional fixed points in Lean

The interface uses vectors `Nat → R` with a dimension parameter `n : Nat`.
`Brouwer.Supported n X` says that coordinates numbered n and above are
zero. In `Near n d X Y` the two-sided error bound d applies at each
index below n. Both `ContinuousOn n A F` and `Scalar n A f` express
pointwise epsilon–delta continuity relative to A with these bounds.
No uniform continuity or differentiability assumption is used.

* `BrouwerBasic` contains the interface and the scalar algebra. These
  lemmas include `Scalar.coord i hi`, `const`, `add`, `neg`, `sub`, `mul`,
  `pow`, `inv`, `div`, `max`, `min`, `restrict` and `comp`, with
  `ContinuousOn.of_coord` and `ContinuousOn.coord` converting the two
  notions. For orders without max/min instances there is also the
  explicit `top` with `Scalar.topC` in `BrouwerCube`.
* `BrouwerChains` implements mod-two coboundary on ordered lists and
  face-center subdivision. The proofs first cancel both orders of
  deleting two vertices, then prove the subdivision chain identity
  by induction. The recursive test adds successive permitted vertex
  labels. Odd parity implies every new label actually occurs.
* `BrouwerSperner` proves odd parity for a frame after any number of
  subdivisions, under opposite-face exclusion rules. The argument
  uses stable predicates in place of a separate geometric realization.
* `BrouwerMesh` uses nested midpoints for the center of each ordered
  face, so the center is not generally the arithmetic barycenter.
  In a face with k vertices each has weight at least 2^(-k-1).
  This gives geometric decay of the diameter under subdivision.
* `BrouwerCompact` proves a cluster-point principle from
  `Upper.CompleteUnit`. It extends the limiting vector one coordinate
  at a time by taking the supremum of attainable lower thresholds.
* `BrouwerSimplex` applies the parity and mesh lemmas to the frame
  consisting of zero and the coordinate vectors. Color zero means
  all components of F are nonpositive. Color i+1 means i is the last
  index of a positive component. A limiting cloud has F exactly zero.
* `BrouwerCube` rescales the box into this simplex and clips the inputs.
  `cube` proves the arbitrary-dimensional fixed point theorem.
  `miranda` proves Poincaré–Miranda with weak face signs.
* `BrouwerBall` applies the latter on a stretched cube containing the
  desired set, via a continuous retraction. `ball` handles any bounded
  sublevel set V ≤ b with b positive and V(tX) ≤ t V(X) for t in [0,1].
  The retraction scales by b/max(b,V(X)), so no square root is needed.
* `Brouwer.coefficient` in `BrouwerCoefficient` specializes this
  to the variation used in the interpolation proof. The sum of
  absolute coefficient differences uses the shift by two and keeps
  only the first n terms. Each original coefficient is bounded by the
  truncated norm by induction. No norm-equivalence premise is required.
* `Brouwer.interpolation` in `BrouwerInterpolation` takes two continuous
  coefficient maps F and G. If Vₙ(F(X))+Vₙ(G(X)) ≤ b on the ball,
  it supplies a vector X with Xᵢ = −F(X)ᵢ−G(X)ᵢ for i < n, all other
  coordinates zero, and the exact polynomial remainder identity used
  in the paper. Neither map needs to have a zero tail.
* `BrouwerPositive` derives the boundedness hypothesis for continuous
  positive definite radial functions by compactness on the surface
  of a cube. In particular, nonnegative quadratic forms are radial,
  and taking the maximum preserves radiality.
* `BrouwerQuadratic` instantiates the result for explicit matrices.
  `quadratic` only requires strict positivity of the form on nonzero
  vectors. `twoQuadratic` handles two nonnegative forms with no common
  nonzero null vector. Normalize the matrices by the two respective
  squared radii before imposing a common upper bound of one.

The fixed point theorems require the continuity and mapping properties
of the specific coefficient update. They do not assert the analytic
estimates, pole exclusions or transfer-function identities that
establish those hypotheses in the physical model.

Build after the restart dependencies with Lean 4.28.0.

```sh
export LEAN_PATH=.:../../restart
for suffix in Basic Chains Sperner Mesh Compact Simplex Cube Ball Coefficient Interpolation Positive Quadratic
do
  name=Brouwer$suffix
  lean -j 2 -o "$name.olean" "$name.lean" || exit 1
done
lean -j 2 -o Brouwer.olean Brouwer.lean
```
-/

#print axioms Brouwer.interpolation
#print axioms Brouwer.twoQuadratic
