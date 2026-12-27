import BarrierCapCrest
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
structure Bound (X : R → Jet R) (B : R) : Prop where
  response : Response X
  pos : 0≤(X 0).v
  capped : ∀ r,0≤r → (X r).v≤(X 0).v ∧ (X 0).v≤(1+r*B)*(X r).v
  grow : ∀ x y,0≤x → x<y → x*(X x).v≤y*(X y).v

theorem armCap {U : Type} (p : Green.Arm U R) (hc : CompleteUnit R) (h : 0<p.mass)
    (a : p.C ≤ B) : Bound p.X B := by
  refine ⟨p.response,le_of_lt h,?_,?_⟩
  · intro r hr
    have l := p.base r hr (p.f r)
    have q := p.a.cs (p.f 0) (p.f r)
    have nn : 0≤p.rho r := (p.tail hr).nn
    have t := mul_nonneg hr (p.b.nonneg (p.f r))
    change p.rho r≤p.mass ∧ p.mass≤(1+r*B)*p.rho r
    have q' : (p.rho r)^2≤p.mass*(p.A (p.f r) (p.f r)) := q
    have s : p.A (p.f r) (p.f r)≤p.rho r := by unfold Green.Arm.rho;grind
    constructor
    · by_cases j : 0<p.rho r
      · have := mul_le_mul_of_nonneg_left s (le_of_lt h)
        apply (mul_le_mul_iff_of_pos_right j).mp
        grind
      grind
    have m := (p.a.shift p.b hr).cs (p.f r) (p.f 0)
    rw [p.base r hr (p.f 0),l] at m
    have i := le_trans (p.op (p.f 0)) (mul_le_mul_of_nonneg_right a (le_of_lt h))
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i hr) nn
    apply (mul_le_mul_iff_of_pos_right h).mp
    unfold Green.Arm.rho Green.Arm.mass at *
    grind
  intro x y l k
  apply nondecreasing (D.id.mul p.smooth.diff) hc l k
  intro r hr
  have a := p.base r hr (p.f r)
  have b := p.a.nonneg (p.f r)
  change 0≤1*p.A (p.f 0) (p.f r)+r*(-p.B (p.f r) (p.f r))
  grind

theorem solverCap {d : Segment w₁ L K} (p : Solver d) : Bound p.model.X (K*L^2) := by
  apply armCap p.model d.complete (by rw [p.atZero];exact d.massPositive)
  change L*d.mass≤K*L^2
  have := mul_le_mul_of_nonneg_left d.massBounds.2 (le_of_lt d.len)
  grind
end BarrierCap
