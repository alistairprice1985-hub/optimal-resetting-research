import VolBV
import CrTransfer
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr Short.Vol
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y a b c L : R}
abbrev UnitR (R : Type) [Field R] [LE R] := {x : R // Coexist.Inside 1 x}

open Classical in
noncomputable def clip (x : R) : UnitR R :=
  if h : Coexist.Inside 1 x then ⟨x,h⟩ else ⟨0,le_refl _,zero_le_one⟩

theorem clipEq (p : Coexist.Inside 1 x) : (clip x).val=x := by unfold clip; rw [dif_pos p]
theorem clipId (x : UnitR R) : clip x.val=x := Subtype.ext (clipEq x.property)

theorem bvSum {f g : R → R} (hf : BV L f) (hg : BV L g) :
    BV L (fun x => f x+g x) := by
  obtain ⟨F,u⟩ := hf
  obtain ⟨G,v⟩ := hg
  refine ⟨fun x => F x+G x,?_⟩
  intro a b i j k
  have := u a b i j k
  have := v a b i j k
  grind

theorem bvConst (L c : R) : BV L (fun _ => c) := BV.mono (fun _ _ _ _ _ => le_refl _)

theorem Ieq (hc : CompleteUnit R) {f g : R → R} (hf : BV L f) (hg : BV L g)
    (l : Below L f g) : Below L (I f) (I g) := by
  have h := (bvOp hc L).compare (t:=1) (f:=f) (g:=g) hf hg
    (by intro x hx; unfold scale; rw [Semiring.one_mul]; exact l _ hx)
  intro x hx
  have v : I f x ≤ 1*I g x := h x hx
  rwa [Semiring.one_mul] at v

theorem Iconst (hc : CompleteUnit R) (c : R) : I (fun _ => c) 1=c := by
  obtain ⟨l,p⟩ := (bvConst 1 c)
  have t := p.integral hc (endpoint zero_le_one)
  have u := p.integral hc ⟨le_refl _,zero_le_one⟩
  have := interval u t (le_refl _) zero_le_one (fun _ _ _ => ⟨le_refl _,le_refl _⟩)
  have := u.zero
  grind

noncomputable def unitLaw (hc : CompleteUnit R) : Law (UnitR R) R (fun _ => True) where
  ok := fun f => BV 1 (fun x => f (clip x))
  I := fun f => I (fun x => f (clip x)) 1
  constant := fun _ => bvConst _ _
  add := fun _ _ => bvSum
  mul := fun _ _ p q => p.mul q
  value := Iconst hc
  sum := by
    intro f g p q
    have t : I (fun x => f (clip x)+g (clip x)) 1=I (fun x => f (clip x)) 1+
        1*I (fun x => g (clip x)) 1 :=
      (bvOp hc 1).linear (t:=1) (f:=fun x => f (clip x)+g (clip x))
        (g:=fun x => f (clip x)) (h:=fun x => g (clip x)) (bvSum p q) p q
        (by intros; grind) _ (endpoint zero_le_one)
    rwa [Semiring.one_mul] at t
  factor := by
    intro c f p
    have t : I (fun x => c*f (clip x)) 1=I (fun _ => (0:R)) 1+
        c*I (fun x => f (clip x)) 1 :=
      (bvOp hc 1).linear (t:=c) (f:=fun x => c*f (clip x))
        (g:=fun _ => 0) (h:=fun x => f (clip x)) ((bvConst 1 c).mul p) (bvConst 1 0) p
        (by intros; grind) _ (endpoint zero_le_one)
    rwa [Iconst hc,show ∀ x : R, 0+x=x by intro x; grind] at t
  mono := fun f g p q a => Ieq hc p q (fun _ _ => a _ trivial) _ (endpoint zero_le_one)

theorem unitBound (hc : CompleteUnit R) {f : UnitR R → R} (h : (unitLaw hc).ok f) :
    ∃ K, 0 < K ∧ ∀ t, -K ≤ f t ∧ f t ≤ K := by
  obtain ⟨_,u⟩ := h
  obtain ⟨K,i,j⟩ := u.bound
  refine ⟨K,i,fun t => ?_⟩
  have := j t.val t.property
  rwa [clipId] at this

theorem unitMono (hc : CompleteUnit R) {f : UnitR R → R}
    (p : ∀ x y : UnitR R, x.val ≤ y.val → f x ≤ f y) : (unitLaw hc).ok f := by
  apply BV.mono
  intro a b l h u
  apply p
  rw [clipEq ⟨l,le_trans h u⟩,clipEq ⟨le_trans l h,u⟩]
  exact h

#print axioms unitLaw
end Band
