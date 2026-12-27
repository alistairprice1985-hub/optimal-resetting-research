import OpticLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
variable {f g : R → R} {K : R}
structure Window (L K : R) (f : R → R) : Prop where
  reg : Reg L f
  bound : ∀ x, Inside L x → 1≤f x ∧ f x≤K
open Classical in
noncomputable def glue (a : R) (f g : R → R) (x : R) := if x<a then f x else g (x-a)
theorem Window.cat (p : Window a K f) (q : Window b K g) :
    Window (a+b) K (glue a f g) := by
  classical
  constructor
  · intro δ d
    obtain ⟨F,h⟩ := p.reg δ d
    obtain ⟨G,i⟩ := q.reg δ d
    let H := glue a F (fun t => F a+K+G t-G 0)
    have u (x y : R) (l : 0≤x) (m : x≤y) (w : y≤a+b) :
        H x≤H y ∧ -(H y-H x+δ)≤glue a f g y-glue a f g x ∧
        glue a f g y-glue a f g x≤H y-H x+δ := by
      unfold H glue
      by_cases j : y<a
      · rw [if_pos j,if_pos (show x<a by grind),if_pos j,if_pos (show x<a by grind)]
        exact ⟨h.inc x y l m (le_of_lt j),h.diff x y l m (le_of_lt j)⟩
      rw [if_neg j,if_neg j]
      by_cases k : x<a
      · rw [if_pos k,if_pos k]
        have := h.inc x a l (le_of_lt k) (le_refl _)
        have := i.inc 0 (y-a) (le_refl _) (by grind) (by grind)
        have := p.bound x ⟨l,le_of_lt k⟩
        have := q.bound (y-a) ⟨by grind,by grind⟩
        grind
      rw [if_neg k,if_neg k]
      have := i.inc (x-a) (y-a) (by grind) (by grind) (by grind)
      have := i.diff (x-a) (y-a) (by grind) (by grind) (by grind)
      grind
    exact ⟨H,fun x y l m w => (u x y l m w).1,fun x y l m w => (u x y l m w).2⟩
  intro x hx
  have := hx.2
  unfold glue
  split
  · exact p.bound x ⟨hx.1,by grind⟩
  exact q.bound _ ⟨by grind,by grind⟩
#print axioms Window.cat
end Optical
