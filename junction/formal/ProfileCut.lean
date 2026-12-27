import OpticJoinFinal
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y K : R} {n k j i m : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Brouwer

namespace Cells
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
  {F : (Nat → R) → Stage R} {a₁ b₁ c₁ T U₁ : (Nat → R) → R}
  {f g : R → R} {V₁ : (Nat → R) → R → R}

open Classical in
noncomputable def cut (x y : R) := if x<y then x else y

theorem bounds (h : 0≤x) (i : 0≤y) : 0≤cut x y ∧ cut x y≤x ∧ cut x y≤y := by
  unfold cut; split <;> grind

theorem cut_scalar (l : Scalar n A T) (r : Scalar n A U₁) :
    Scalar n A (fun p => cut (T p) (U₁ p)) := by
  intro p hp e he
  obtain ⟨d,dp,h⟩ := l.pair r hp he
  refine ⟨d,dp,?_⟩
  intro q hq i
  have := h q hq i
  dsimp only [cut]
  split <;> split <;> grind

theorem zero_reg (f : R → R) : Reg 0 f := by
  apply (regularC (L:=(0:R)) (f 0)).agree
  intro x hx
  have : x=0 := le_antisymm hx.2 hx.1
  rw [this]

theorem slice (hc : CompleteUnit R) (p : Reg x (glue L f g)) (r : Reg L f)
    (hx : 0≤x) (hl : 0≤L) :
    Reg (x-cut x L) g ∧ I (glue L f g) x=I f (cut x L)+I g (x-cut x L) := by
  classical
  have i := bounds hx hl
  have a := p.restrict i.2.1
  have b := r.restrict i.2.2
  have j := (Pr.primitive a hc).delta (Pr.primitive b hc) hc
    (le_refl _) i.1 (le_refl _) (by
      intro t l u; unfold glue; rw [if_pos (lt_of_lt_of_le u i.2.2)])
  rw [a.zero hc i.1,b.zero hc i.1] at j
  by_cases l : x<L
  · rw [cut,if_pos l,show x-x=0 by grind,(zero_reg g).zero hc (le_refl _)]
    rw [cut,if_pos l] at j
    exact ⟨zero_reg g,by grind⟩
  have h : L+(x-L)≤x := by grind
  have v := p.translate hl h
  have eq (t : R) (u : Inside (x-L) t) : g t = glue L f g (L+t) := by
    unfold glue
    rw [if_neg (show ¬L+t<L by have := u.1; grind),show L+t-L=t by grind]
  have g0 := v.agree eq
  have z := p.shiftI hc hl (show 0≤x-L by grind) h
  rw [show L+(x-L)=x by grind, ←g0.equalI v hc ⟨by grind,le_refl _⟩ eq] at z
  rw [cut,if_neg l] at j ⊢
  exact ⟨g0,by grind⟩

theorem constant (hc : CompleteUnit R) (t : 0≤x) (c : R) : I (fun _ => c) x=x*c := by
  have p := (Pr.affine hc x 0 c).eqn x ⟨t,le_refl _⟩
  grind

theorem same (eq : ∀ p, A p → T p=U₁ p) (s : Scalar n A U₁) : Scalar n A T := by
  intro p hp e he
  obtain ⟨d,a,b⟩ := s p hp e he
  refine ⟨d,a,?_⟩
  intro q hq r
  rw [eq p hp,eq q hq]; exact b q hq r

end Cells
end Optical

