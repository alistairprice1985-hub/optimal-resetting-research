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

/-- The frequency variable has been scaled by K. The coefficients
    may therefore incorporate factors K for P and 1/K for W. -/
structure Reference (q : Model R) (r M : R) : Prop where
  path : ∃ a b u v, High.Valid r a u ∧ High.Valid r b v ∧ 2*(a+b)=3 ∧
    High.Representation r (High.fullC u v) q.P.f ∧
    High.Representation r (High.fullS u v) q.S.f ∧
    High.Representation r (High.via u v) q.V.f ∧
    High.Representation r (High.both u v) q.W.f
  P : PositiveExpansion q.P.complex q.P.f
  S : PositiveExpansion q.S.complex q.S.f
  V : PositiveExpansion q.V.complex q.V.f
  W : PositiveExpansion q.W.complex q.W.f
  left : Modes r q.x
  right : Modes r q.y
  value : M = q.P.f 0 r+q.S.f 0 r*q.x.jet.v+q.V.f 0 r*q.y.jet.v+
    q.W.f 0 r*(r*q.x.jet.v*q.y.jet.v)

theorem Reference.controls (p : Reference q r M) (hr : 0 < r) :
    High.Control r q.P.f ∧ High.Control r q.S.f ∧
      High.Control r q.V.f ∧ High.Control r q.W.f := by
  obtain ⟨a,b,u,v,g,h,s,p,l,w,y⟩ := p.path
  exact High.pathGrowth (by grind) g h s p l w y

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
  exact High.halfMean hr (by grind : z.re^2 ≤ 9*r) sq_nonneg bound u v w s
    (magNN _) (magNN _) (YLow.spectralBounds hr px).1.nn (YLow.spectralBounds hr py).1.nn
    (p.left.half hr z pos bound) (p.right.half hr z pos bound) p.value g

#print axioms Reference.half

end Bridge
