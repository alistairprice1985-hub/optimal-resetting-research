import CorrectSharp
import CorrectShrink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Uniform over both assignments, all path shapes, both hanging lengths and all tie locations.
Neither the rate gap nor the leading scaled excess needs to have a prescribed limit. -/
theorem uniformLower (hc : CompleteUnit R) {ξ δ : R} (xp : 0<ξ) (sq : ξ^2=2)
    (cutoff : 3645*δ^4<16*ξ ∨ 10935*δ^4<64*ξ) :
    ∃ h : R, 0<h ∧ ∀ f : Tree R, f.e<h → (3645*δ^4<16*ξ ∨ f.a=0) →
      2+9*f.e*δ<9*f.K*f.L^2 := by
  apply Classical.byContradiction
  intro no
  let P := fun f : Tree R => (3645*δ^4<16*ξ ∨ f.a=0) ∧ 9*f.K*f.L^2≤2+9*f.e*δ
  have s (h : R) (p : 0<h) : ∃ f : Tree R, f.e<h ∧ P f := by
    apply Classical.byContradiction
    intro u
    apply no
    refine ⟨h,p,?_⟩
    intro f k q
    apply Classical.byContradiction
    intro z
    exact u ⟨f,k,q,by grind⟩
  obtain ⟨f,el,c⟩ := treeSequence hc P s
  have u (i : Nat) : ∃ t, 9*(f i).K*(f i).L^2=2+9*(f i).e*t := by
    obtain ⟨t,j⟩ := divide (show 0<9*(f i).e by have := (f i).ep;grind) (9*(f i).K*(f i).L^2-2)
    exact ⟨t,by grind⟩
  let a := fun i => Classical.choose (u i)
  have k (i : Nat) : 9*(f i).K*(f i).L^2=2+9*(f i).e*a i := Classical.choose_spec (u i)
  have y (i : Nat) := (f i).excess hc (k i)
  have b (i : Nat) : a i≤δ := YLow.cancel (f i).ep (by have := k i;have := (c i).2;grind)
  obtain ⟨Δ,σ,l,t⟩ := compact hc (fun i => (f i).ep) el (fun i => le_of_lt (y i))
    (lt_of_lt_of_le (y 0) (b 0)) (Late.all b)
  obtain ⟨p,j,q⟩ := regulatedSharp hc (fun i => f (σ i)) _ Δ ξ xp sq
    (fun i => k (σ i)) (el.pick l) t
  have r := t.le (Lim.const δ) (Late.all (fun i => b (σ i)))
  have x := YLow.product p p r r
  have z := mul_nonneg p p
  have e : Δ^4≤δ^4 := by have := YLow.product z z x x;grind
  have h : ¬3645*δ^4<16*ξ := by grind
  have := q (Late.all (fun i => (c (σ i)).1.resolve_left h))
  grind
#print axioms uniformLower
end Correct
