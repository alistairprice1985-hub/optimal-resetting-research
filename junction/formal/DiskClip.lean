import DiskGlue
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R}

open Classical in
noncomputable def least (f g : Plane R) : Plane R := fun x y =>
  if f x y ≤ g x y then f x y else g x y

theorem Cont.least (f : Cont F x y) (g : Cont G x y) : Cont (least F G) x y := by
  intro ε p
  apply ((f ε p).and (g ε p)).imp
  intro i j e
  unfold Close DiskProof.least at *
  split <;> split <;> grind

/- Extension through the tangent point. On the open right half-plane,
    cap the nonnegative weighted function by A times the real part. -/
open Classical in
noncomputable def clip (A : R) (F : Plane R) : Plane R := fun x y =>
  if 0 < x then least F (fun i _ => A*i) x y else 0

theorem clip_eq (p : 0 < x) (h : F x y ≤ A*x) : clip A F x y = F x y := by
  rw [clip,if_pos p,least,if_pos h]

theorem clip_nonpos (p : x ≤ 0) (F : Plane R) (A y : R) : clip A F x y = 0 := by
  rw [clip,if_neg (by grind)]

theorem clip_cont (pa : 0 ≤ A) (nn : ∀ x y, 0 < x → 0 ≤ F x y)
    (h : ∀ x y, 0 < x → Cont F x y) (x y : R) :
    Cont (clip A F) x y := by
  have a : Cont (fun i _ => A*i) x y := (Cont.const A).mul Cont.real
  have b : Cont (fun i _ => i) x y := Cont.real
  by_cases t : 0 < x
  · apply ((h x y t).least a).localEq
    apply (b.lower t).imp
    intro i j q; rw [clip,if_pos q]
  intro ε p
  apply (a.upper (show A*x < ε by
    have := mul_nonpos_of_nonneg_of_nonpos pa (show x ≤ 0 by grind)
    grind)).imp
  intro i j q
  rw [clip_nonpos (by grind)]
  by_cases z : 0 < i
  · have := nn i j z
    have := mul_nonneg pa (show 0 ≤ i by grind)
    rw [clip,if_pos z,least]
    unfold Close; split <;> grind
  rw [clip_nonpos (by grind)]
  exact center p _

#print axioms clip_cont

end DiskProof
