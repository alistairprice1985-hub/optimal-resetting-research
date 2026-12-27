import CorrectGate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
namespace Gate
variable {f : R → R → R} {d L K y : R}
theorem Contest.criterion (h : Contest f K L) (hc : CompleteUnit R) (p : 0<d) (q : d<L)
    (a : ∀ r, Inside L r → Winner (f 0) r → r<d)
    (b : ∀ r, Inside L r → Winner (f 1) r → d<r)
    (gap : ∀ y, Inside 1 y → ¬Winner (f y) d) :
    ∃ y r s, Inside 1 y ∧ r<d ∧ d<s ∧ s≤L ∧ Winner (f y) r ∧ Winner (f y) s := by
  have ex (y : R) (i : Inside 1 y) : ∃ r, Inside L r ∧ Winner (f y) r := by
    obtain ⟨_,j⟩ := h.diff y i
    obtain ⟨r,u,v,t⟩ := j.minimum hc (le_refl _) (lt_trans p q)
    refine ⟨r,⟨u,v⟩,u,?_⟩
    intro x z
    by_cases e : x≤L
    · exact t x z e
    exact le_trans (t L (le_of_lt (lt_trans p q)) (le_refl _)) (h.rise y i x (by grind))
  have lt (y : R) {r s : R} (w : Winner (f y) r) (n : 0≤s) (k : ¬Winner (f y) s) : f y r<f y s := by
    have := w.2 s n
    by_cases z : f y r=f y s
    · exact False.elim (k ⟨n,fun t l => by rw [←z];exact w.2 _ l⟩)
    grind
  obtain ⟨x,i,u⟩ := ex 0 ⟨le_refl _,zero_le_one⟩
  obtain ⟨z,j,v⟩ := ex 1 ⟨zero_le_one,le_refl _⟩
  have l : Side f 0 d d L 0 := by
    refine ⟨x,i.1,le_of_lt (a _ i u),?_⟩
    intro t r m
    have z : 0≤t := by grind
    exact lt 0 u z (fun w => by have := a _ ⟨z,m⟩ w;grind)
  have r : Side f d L 0 d 1 := by
    refine ⟨z,le_of_lt (b _ j v),j.2,?_⟩
    intro t k m
    exact lt 1 v k (fun w => by have := b _ ⟨k,by grind⟩ w;grind)
  obtain ⟨y,o,s,iy,ol,sl,ow,sw⟩ := h.pivot hc p q l r
  have g := gap y iy
  have oq : o<d := by grind
  by_cases m : s≤L
  · exact ⟨y,o,s,iy,oq,by grind,m,ow,sw⟩
  exact ⟨y,o,L,iy,oq,q,le_refl _,ow,le_of_lt (lt_trans p q),
    fun x u => le_trans (h.rise y iy s (by grind)) (sw.2 _ u)⟩
#print axioms Contest.criterion
end Gate
end Correct
