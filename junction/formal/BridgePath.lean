import BridgeArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

structure Curve (R : Type) where
  f : Table R
  complex : C R → C R

structure Model (R : Type) where
  P : Curve R
  S : Curve R
  V : Curve R
  W : Curve R
  x : Arm R
  y : Arm R

variable [Euclidean R] {q : Model R} {M : R}

def mean (q : Model R) (z : C R) : C R :=
  q.P.complex z + q.S.complex z*q.x.response z + q.V.complex z*q.y.response z +
    q.W.complex z*(z*q.x.response z*q.y.response z)

/-- Local bounds on the disk of radius 9r. The bridge uses only row
    zero. The other rows may repeat this row. -/
structure Growth (r : R) (f : Table R) : Prop where
  nn : ∀ j t, 0 ≤ t → 0 ≤ f j t
  near : ∀ j t, 0 ≤ t → t ≤ 9*r → f j t ≤ 2^64*f j r

theorem growthOfControl {f : Table R} (h : High.Control r f) :
    Growth r f := ⟨h.nn,h.near⟩

def PathGrowth (r : R) (q : Model R) :=
  Growth r q.P.f ∧ Growth r q.S.f ∧ Growth r q.V.f ∧ Growth r q.W.f

/-- The older path product argument is sufficient for these bounds. -/
theorem growthOfProducts (hr : 0 < r) (h : ∃ a b u v, High.Valid r a u ∧ High.Valid r b v ∧ 2*(a+b)=3 ∧
    High.Representation r (High.fullC u v) q.P.f ∧
    High.Representation r (High.fullS u v) q.S.f ∧
    High.Representation r (High.via u v) q.V.f ∧
    High.Representation r (High.both u v) q.W.f) :
    PathGrowth r q := by
  obtain ⟨a,b,u,v,g,h,s,p,l,w,y⟩ := h
  obtain ⟨i,j,k,m⟩ := High.pathGrowth (le_of_lt hr) g h s p l w y
  exact ⟨growthOfControl i,growthOfControl j,growthOfControl k,growthOfControl m⟩

/-- The radial inequality is all the complex argument requires.
    Direct products need no rearrangement of a double series. -/
structure Radial (P : C R → C R) (f : Table R) : Prop where
  bound : ∀ z, mag (P z) ≤ f 0 (mag z)

theorem PositiveExpansion.radial {P : C R → C R} {f : Table R}
    (p : PositiveExpansion P f) : Radial P f := ⟨p.bound⟩

/-- The frequency variable has been scaled by K. The coefficients
    may therefore incorporate factors K for P and 1/K for W. -/
structure Reference (q : Model R) (r M : R) : Prop where
  path : 0 < r → PathGrowth r q
  P : Radial q.P.complex q.P.f
  S : Radial q.S.complex q.S.f
  V : Radial q.V.complex q.V.f
  W : Radial q.W.complex q.W.f
  left : Modes r q.x
  right : Modes r q.y
  value : M = q.P.f 0 r+q.S.f 0 r*q.x.jet.v+q.V.f 0 r*q.y.jet.v+
    q.W.f 0 r*(r*q.x.jet.v*q.y.jet.v)

theorem Reference.controls (p : Reference q r M) (hr : 0 < r) :
    Growth r q.P.f ∧ Growth r q.S.f ∧ Growth r q.V.f ∧ Growth r q.W.f :=
  p.path hr

section
variable {X J : R} {P S V W : Table R}
/-- Radial estimate for J=|M(z²)| with X=Re z and t=|z|². -/
theorem halfMean (hr : 0 < r) (rad : X^2 ≤ 9*r)
    (ht : 0 ≤ t) (h : t ≤ 9*r)
    (p : Growth r P) (s : Growth r S) (v : Growth r V) (w : Growth r W)
    (aa : 0 ≤ A) (bb : 0 ≤ B) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (u : X^2*A ≤ 9*r*a) (l : X^2*B ≤ 9*r*b)
    (val : M = P 0 r+S 0 r*a+V 0 r*b+W 0 r*(r*a*b))
    (tri : J ≤ P 0 t+S 0 t*A+V 0 t*B+W 0 t*(t*A*B)) :
    X^4*J ≤ 2^64*2916000*r^2*M := by
  have it := High.scaledSide hr rad aa pa u
  have jt := High.scaledSide hr rad bb pb l
  have tr : X^4*J ≤ P 0 t*(X^2*X^2)+S 0 t*(X^2*A*X^2)+V 0 t*(X^2*B*X^2)+
      W 0 t*(t*(X^2*A)*(X^2*B)) := by
    have := mul_le_mul_of_nonneg_left tri (show 0 ≤ X^4 by have := sq_nonneg (a:=X^2); grind)
    grind
  have j := High.totalBudget (le_refl r) (by grind) ht (by grind) it jt
    (P₀:=P 0 r) (S₀:=S 0 r) (V₀:=V 0 r) (W₀:=W 0 r) (α:=2^64)
    ⟨p.nn 0 t ht,p.near 0 t ht h⟩ ⟨s.nn 0 t ht,s.near 0 t ht h⟩
    ⟨v.nn 0 t ht,v.near 0 t ht h⟩ ⟨w.nn 0 t ht,w.near 0 t ht h⟩ tr
  rw [←val] at j
  apply (mul_le_mul_iff_of_pos_left hr).mp
  grind


end

theorem Reference.tri (p : Reference q r M) (z : C R) :
    mag (mean q z) ≤ q.P.f 0 (mag z)+q.S.f 0 (mag z)*mag (q.x.response z)+
    q.V.f 0 (mag z)*mag (q.y.response z)+
    q.W.f 0 (mag z)*(mag z*mag (q.x.response z)*mag (q.y.response z)) := by
  have g := mul_le_mul_of_nonneg_right (p.S.bound z) (magNN (q.x.response z))
  have h := mul_le_mul_of_nonneg_right (p.V.bound z) (magNN (q.y.response z))
  have m := mul_le_mul_of_nonneg_right (p.W.bound z)
    (mul_nonneg (mul_nonneg (magNN z) (magNN (q.x.response z))) (magNN (q.y.response z)))
  let a := q.P.complex z
  let b := q.S.complex z*q.x.response z
  let c := q.V.complex z*q.y.response z
  let d := q.W.complex z*(z*q.x.response z*q.y.response z)
  have l : mag (mean q z) ≤ mag a+mag b+mag c+mag d := by
    change mag (a+b+c+d) ≤ _
    have := magAdd a b
    have := magAdd (a+b) c
    have := magAdd (a+b+c) d
    grind
  unfold a b c d at l
  simp only [magMul] at l
  have := p.P.bound z
  grind

theorem Reference.half (p : Reference q r M) (hr : 0 < r) (z : C R)
    (pos : 0 < z.re) (bound : (mag z)^2 ≤ 9*r) :
    z.re^4*mag (mean q (z*z)) ≤ 2^64*2916000*r^2*M := by
  obtain ⟨u,v,w,s⟩ := p.controls hr
  have g := p.tri (z*z)
  rw [magMul,show mag z*mag z=(mag z)^2 by grind] at g
  have t := magSq z
  have l := sq_nonneg (a:=z.im)
  have px := (p.left.spectral.spectral hr)
  have py := (p.right.spectral.spectral hr)
  exact halfMean hr (by grind : z.re^2 ≤ 9*r) sq_nonneg bound u v w s
    (magNN _) (magNN _) (YLow.spectralBounds hr px).1.nn (YLow.spectralBounds hr py).1.nn
    (p.left.half hr z pos bound) (p.right.half hr z pos bound) p.value g

#print axioms Reference.half

end Bridge

