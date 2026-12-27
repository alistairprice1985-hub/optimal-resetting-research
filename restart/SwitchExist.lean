import Switch
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open FiniteChain

theorem attained (hc : CompleteUnit R) (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : Physical H xs p t)
    (cp : 0<c) : ∃ x, Min (withDelay H xs p t) c x := by
  have a := Minimal.freeze (degree H hH xs nd _ (validTerms R xs nd) p hp norm).2 t
  have b := productPaid (ok.denominator nd norm) (lengthPositive norm) cp
  let M := withDelay H xs p t c
  obtain ⟨δ,X,dp,xp,l⟩ := excess a b (M 0)
  have q := zero_lt_one (R:=R)
  obtain ⟨x,xl,xu,best⟩ := Critical.attain hc (show 0<X by grind) b.expr (Form.general a).expr
    (fun _ h _ => ok.positiveA nd norm h)
  refine ⟨x,xl,?_⟩
  intro y yp
  by_cases yb : y≤X
  · exact best y yp yb
  apply le_trans (show M x ≤ M 0 from best 0 (le_refl _) (by grind))
  apply (mul_le_mul_iff_of_pos_right (ok.positiveA nd norm yp)).mp
  unfold withDelay
  rw [Critical.denom (ok.positiveA nd norm yp)]
  have := l y (by grind)
  grind

variable {M : R → R → R}

/-- Saturating at a single cost leaves every other cost with at most one minimizer. -/
theorem exclusive (u : ∀ bs : List (Block R), bs.Pairwise (fun a b => b.cost<a.cost) →
    (∀ b ∈ bs, Qualified M b) → 2*weight bs ≤ 2*k)
    {rates : List R} (l : rates.length=k+1) (h : Qualified M ⟨c,rates⟩) (ep : 0<e)
    (ne : e≠c) (v : Min M e x) (w : Min M e y) : x=y := by
  have no (a b : R) (z : a<b) (v : Min M e a) (w : Min M e b) : False := by
    have j : Qualified M ⟨e,[a,b]⟩ := by
      refine ⟨ep,by simp [z],?_⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> assumption
    by_cases ec : e<c
    · have i := u [⟨c,rates⟩,⟨e,[a,b]⟩] (by simp [ec]) (by
        intro s hs; simp at hs; rcases hs with rfl|rfl <;> assumption)
      simp [weight,l] at i; omega
    have ce : c<e := by grind
    have i := u [⟨e,[a,b]⟩,⟨c,rates⟩] (by simp [ce]) (by
      intro s hs; simp at hs; rcases hs with rfl|rfl <;> assumption)
    simp [weight,l] at i; omega
  by_cases xy : x<y
  · exact False.elim (no x y xy v w)
  by_cases yx : y<x
  · exact False.elim (no y x yx w v)
  grind

#print axioms attained
#print axioms exclusive
end Switch
