import DiskJet
import DiskExtreme
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f : Plane R}

/-- A positive interior value for a subharmonic squared modulus
    cannot maximize the strictly perturbed function. -/
theorem noInterior (jet : LogJet f x y) (pos : 0 < f x y)
    (he : 0 < e) (int : rad Z x y < r^2)
    (top : ∀ a b, rad Z a b ≤ r^2 → f a b+e*rad Z a b ≤ f x y+e*rad Z x y) :
    False := by
  obtain ⟨a,b,c,d,u,eq⟩ := jet
  obtain ⟨δ,p,m⟩ := (radCont Z).upper int
  have t := u.add (Axes.quadratic e Z x y)
  have l : b+e ≤ 0 := by
    apply t.1.maximum p
    intro h l r
    rw [Semiring.add_zero]
    exact top _ _ (by have := m (x+h) y (by unfold Close; grind) (center p y); grind)
  have q : d+e ≤ 0 := by
    apply t.2.maximum p
    intro h l r
    rw [Semiring.add_zero]
    exact top _ _ (by have := m x (y+h) (center p x) (by unfold Close; grind); grind)
  have := mul_pos pos (show 0 < -(b+d) by grind)
  have := sq_nonneg (a:=a)
  have := sq_nonneg (a:=c)
  grind

theorem radNN (Z x y : R) : 0 ≤ rad Z x y := by
  have := sq_nonneg (a:=x-Z)
  have := sq_nonneg (a:=y)
  unfold rad; grind

theorem maxPrinciple (hc : CompleteUnit R) (hr : 0 < r)
    (reg : Regular Z r f) (nn : 0 ≤ B)
    (edge : ∀ a b, rad Z a b = r^2 → f a b ≤ B)
    (pt : rad Z x y ≤ r^2) : f x y ≤ B := by
  by_cases h : B < f x y
  · have pr : 0 < r^2 := by have := mul_pos hr hr; grind
    obtain ⟨e,he,t,_⟩ := smaller (mul_pos (show 0 < f x y-B by grind)
      (inv_pos_iff.mpr pr)) hr
    have t1 := (lt_mul_inv_iff_mul_lt _ _ pr).mp t
    let g := fun a b => f a b + e*rad Z a b
    have v : ∀ a b, rad Z a b ≤ r^2 → Cont g a b :=
      fun a b p => (reg.cont _ _ p).add ((Cont.const e).mul (radCont Z))
    obtain ⟨i,j,p,hi⟩ := DiskProof.extreme hc hr v
    have w := hi x y pt
    have l := mul_le_mul_of_nonneg_left p (show 0 ≤ e by grind)
    have m := mul_nonneg (show 0 ≤ e by grind) (radNN Z x y)
    unfold g at w
    have big : B < f i j := by grind
    have int : rad Z i j < r^2 := by
      by_cases q : rad Z i j = r^2
      · have := edge i j q; grind
      grind
    exact False.elim (noInterior (reg.jet _ _ int) (by grind) he int hi)
  grind

#print axioms maxPrinciple

end DiskProof
