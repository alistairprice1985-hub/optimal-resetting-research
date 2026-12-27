import FirstStep
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree
namespace FirstStep
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
theorem globalBound (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0)
    (M : Fn R) (ρ : R) (hρ : 0 < ρ)
    (sol : ∀ t r, 0 ≤ t → t < ρ → 0 ≤ r → r < ρ → Solves H xs p t r (M t r))
    (nc : ∃ r, 0 < r ∧ M 0 r ≠ M 0 0 ∧ det H xs ms 0 r ≠ 0 ∧
        Solves H xs p 0 r (M 0 r)) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin M t r → 3 ≤ xs.length ∧ r^(xs.length-2) ≤ K*t := by
  obtain ⟨d,hd,e⟩ := ratio H hH xs nd ms sg hm p hp norm hD M ρ hρ sol
  obtain ⟨s,_,vary,inv,atS⟩ := nc
  have e0 := cleared H xs nd ms sg hm p 0 0 _ (sol 0 0 (by grind) hρ (by grind) hρ)
  have es := cleared H xs nd ms sg hm p 0 s _ atS
  have an : A H xs ms p 0 s ≠ 0 := by
    intro az
    rw [az] at es
    unfold A at az
    grind
  have bn : A H xs ms p 0 0 ≠ 0 := by unfold A; grind
  have k : ∃ r, B H xs ms p 0 r*A H xs ms p 0 0 ≠ B H xs ms p 0 0*A H xs ms p 0 r := by
    refine ⟨s,?_⟩
    rw [← es,← e0]
    intro hyp
    have eq : (M 0 s - M 0 0)*A H xs ms p 0 0*A H xs ms p 0 s = 0 := by grind
    grind
  have a0 : A H xs ms p 0 0 = det H xs ms 0 0 := by unfold A; grind
  rw [a0] at k
  obtain ⟨u,K,hu,hK,h⟩ := Chain.uniform H hH xs nd ms hm p hp norm hD k
  obtain ⟨δ,hδ,h1,h2⟩ := smaller hd hu
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r ht a hr b loc
  apply h t r ht (by grind) hr (by grind)
  apply transfer M _ _ t r d hr (by grind) _ loc
  exact fun y hy yl => (e t y ht (by grind) hy yl).2

#print axioms globalBound
end FirstStep
