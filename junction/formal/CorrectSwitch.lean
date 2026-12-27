import CorrectConstant
import CoexistContinuous
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Coexist
variable {F G : R → R → R} {y : R}
def Wins (F G : R → R → R) (y : R) :=
  ∃ x, Inside 1 x ∧ ∀ z, Inside 1 z → F y x < G y z

theorem apart (h : Wins F G y) (k : Wins G F y) : False := by
  obtain ⟨x,i,a⟩ := h
  obtain ⟨z,j,b⟩ := k
  have := a z j; have := b x i; grind

theorem winsOpen (hc : CompleteUnit R) (f : Coexist.Cont 1 F) (g : Coexist.Cont 1 G)
    (i : Inside 1 y) (h : Wins F G y) :
    ∃ d, 0 < d ∧ ∀ z, Inside 1 z → y-d < z → z < y+d → Wins F G z := by
  obtain ⟨x,j,a⟩ := h
  have u : Coexist.Cont 1 (fun y _ => F y x) := by
    intro w r iw _ e ep
    obtain ⟨d,dp,h⟩ := f w x iw j.1 e ep
    exact ⟨d,dp,fun z _ iz _ l t _ _ => h z x iz j.1 l t (by grind) (by grind)⟩
  have t := g.add ((Coexist.Cont.const (-1)).mul u)
  obtain ⟨d,dp,s⟩ := tube hc zero_lt_one (t.stable 1) i
    (fun r ir => by have := a r ir; grind)
  refine ⟨d,dp,fun z iz l b => ⟨x,j,?_⟩⟩
  intro r ir
  have := s z iz l b r ir
  grind

def Tie (F G : R → R → R) :=
  ∃ y x z, 0 < y ∧ y < 1 ∧ Inside 1 x ∧ Inside 1 z ∧ F y x=G y z ∧
    ∀ t, Inside 1 t → F y x ≤ F y t ∧ F y x ≤ G y t

theorem switch (hc : CompleteUnit R) (f : Coexist.Cont 1 F) (g : Coexist.Cont 1 G)
    (df : ∀ y, Inside 1 y → ∃ q, Short.D (F y) q)
    (dg : ∀ y, Inside 1 y → ∃ q, Short.D (G y) q)
    (l : Wins F G 0) (r : Wins G F 1) : Tie F G := by
  let S := fun y => Inside 1 y ∧ Wins F G y
  obtain ⟨y,i,u,a⟩ := Coexist.sup hc zero_lt_one S
    ⟨⟨le_refl _,zero_le_one⟩,l⟩ (fun _ t => t.1)
  have q : ¬ Wins G F y := by
    intro h
    obtain ⟨d,p,k⟩ := winsOpen hc g f i h
    obtain ⟨x,j,t⟩ := a d p
    have := u x j
    exact apart j.2 (k x j.1 t (by grind))
  have hi : y<1 := by have := i.2; grind
  have p : ¬ Wins F G y := by
    intro h
    obtain ⟨d,dp,k⟩ := winsOpen hc f g i h
    obtain ⟨x,xp,xd,xl⟩ := smaller dp (show 0<1-y by grind)
    have j : Inside 1 (y+x) := ⟨by have := i.1;grind,by grind⟩
    have := u _ ⟨j,k _ j (by grind) (by grind)⟩
    grind
  obtain ⟨_,a⟩ := df y i
  obtain ⟨_,b⟩ := dg y i
  obtain ⟨x,xl,xu,m⟩ := a.minimum hc (le_refl _) zero_lt_one
  obtain ⟨z,zl,zu,n⟩ := b.minimum hc (le_refl _) zero_lt_one
  have eq : F y x = G y z := by
    by_cases h : F y x < G y z
    · exact False.elim (p ⟨x,⟨xl,xu⟩,fun t j => lt_of_lt_of_le h (n t j.1 j.2)⟩)
    by_cases k : G y z < F y x
    · exact False.elim (q ⟨z,⟨zl,zu⟩,fun t j => lt_of_lt_of_le k (m t j.1 j.2)⟩)
    grind
  refine ⟨y,x,z,by have := i.1;grind,hi,⟨xl,xu⟩,⟨zl,zu⟩,eq,fun t j => ⟨m t j.1 j.2,?_⟩⟩
  rw [eq]
  exact n t j.1 j.2
#print axioms switch
end Correct
