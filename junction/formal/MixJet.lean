import ShortJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Mix
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {A B : R → R}

theorem derivative
    (k : ∀ r, 0 ≤ r → ∃ C : R, 0 ≤ C ∧ ∀ h, 0 ≤ r+h →
      -h^2*C ≤ A (r+h)-A r-h*B r ∧ A (r+h)-A r-h*B r ≤ h^2*C) : D A B := by
  classical
  apply D.ofJet
  intro r hr
  obtain ⟨C,hn,p⟩ := k r hr
  let e := fun h => A (r+h)-A r-h*B r
  let w : Fn R := fun _ h => if 0 ≤ r+h then (h^2)⁻¹*e h else 0
  have eq (h : R) (h0 : h ≠ 0) : h^2*((h^2)⁻¹*e h) = e h := by
    have a := Field.inv_mul_cancel (a:=h) h0
    have t : h^2 ≠ 0 := by
      have l := congrArg (fun x => x^2) a
      dsimp only at l
      intro z
      have v : h^2*(h⁻¹)^2 = 1 := by grind
      rw [z] at v; grind
    have := Field.inv_mul_cancel (a:=h^2) t
    rw [←Semiring.mul_assoc]
    grind
  refine ⟨1,zero_lt_one,w,?_,?_⟩
  · refine ⟨1+C,by grind,?_⟩
    intro a h _ _ _ _
    unfold w
    split
    · next l =>
      by_cases t : h=0
      · subst h; unfold e; grind
      have hs : 0 < h^2 := by
        by_cases u : 0 < h
        · have := mul_pos u u; grind
        have d : h < 0 := by grind
        have := mul_pos_of_neg_of_neg d d; grind
      have b := eq h t
      have := p h l
      constructor <;> apply YLow.cancel hs <;> unfold e at * <;> grind
    · grind
  intro h _ _ hx
  unfold w
  rw [if_pos hx]
  by_cases t : h=0
  · subst h; grind
  have := eq h t
  unfold e at *
  grind

#print axioms derivative
end Short.Mix
