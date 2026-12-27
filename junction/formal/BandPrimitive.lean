import BandActual
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {a b x y L K : R} {f g : R → R}

noncomputable def green (f : R → R) (L x : R) := I (fun t => low x t*f t) L
noncomputable def tail (f : R → R) (L x : R) := I f L-I f (low x L)
noncomputable def linearPart (f : R → R) (a x : R) := I (fun t => t*f t) x-a*I f x

theorem integralAt (hc : CompleteUnit R) (p : BV 1 f) (h : Coexist.Inside 1 L) :
    Integral f L (I f L) := by obtain ⟨_,q⟩ := p; exact q.integral hc h

theorem localEq (hc : CompleteUnit R) (p : BV 1 f) (q : BV 1 g)
    (l : 0 ≤ a) (j : a ≤ b) (k : b ≤ 1) (e : ∀ t, a ≤ t → t ≤ b → f t=g t) :
    I f b-I f a=I g b-I g a := by
  have h : a+(b-a)=b := by grind
  have d : 0 ≤ b-a := by grind
  have u := change hc p l d (by grind)
  have v := change hc q l d (by grind)
  rw [h] at u v
  rw [←u,←v]
  congr 2
  funext t
  have := mul_nonneg d t.property.1
  have := mul_le_mul_of_nonneg_left t.property.2 d
  apply e <;> grind

theorem scalar (hc : CompleteUnit R) (p : BV 1 f) (a : R)
    (h : Coexist.Inside 1 x) : I (fun t => a*f t) x=a*I f x := by
  have z := (bvOp hc 1).linear (f:=fun t => a*f t) (g:=fun _ => 0) (h:=f) (t:=a)
    ((bvConst 1 a).mul p) (zeroBV 1) p (by intro t _; grind) x h
  change I _ x=I _ x+a*I f x at z
  rw [zeroPrim hc h] at z
  grind

theorem affinePart (hc : CompleteUnit R) (p : BV 1 f) (a : R)
    (h : Coexist.Inside 1 x) :
    I (fun t => (t-a)*f t) x=linearPart f a x := by
  have w : BV 1 (fun t : R => t) := BV.mono (fun _ _ _ i _ => i)
  have c : BV 1 (fun t => t-a) := BV.mono (fun _ _ _ i _ => by grind)
  have z := (bvOp hc 1).linear (f:=fun t => (t-a)*f t) (g:=fun t => t*f t) (h:=f) (t:=-a)
    (c.mul p) (w.mul p) p (by intro t _; grind) x h
  change I (fun t => (t-a)*f t) x=I (fun t => t*f t) x+(-a)*I f x at z
  unfold linearPart
  grind

theorem greenExpr (hc : CompleteUnit R) (p : BV 1 f) (h : Coexist.Inside 1 L)
    (hx : 0 ≤ x) : green f L x=linearPart f x (low x L)+x*I f L := by
  have hl := h.1
  have hu := h.2
  have l : 0 ≤ low x L := by unfold low; split <;> grind
  have j : low x L ≤ L := by unfold low; split <;> grind
  have s : Coexist.Inside 1 (low x L) := ⟨l,le_trans j hu⟩
  have w : BV 1 (fun t : R => t) := BV.mono (fun _ _ _ i _ => i)
  have q := weighted p x
  have v : BV 1 (fun t => t*f t) := w.mul p
  have i := localEq hc q v (le_refl _) l s.2 (by
    intro t _ i
    unfold low at *
    split <;> grind)
  rw [(integralAt hc q ⟨le_refl _,zero_le_one⟩).zero,(integralAt hc v ⟨le_refl _,zero_le_one⟩).zero] at i
  unfold green linearPart
  by_cases e : x ≤ L
  · have d := localEq hc q (show BV 1 (fun t => x*f t) from (bvConst 1 x).mul p) l j hu
      (by intro t k _; unfold low at k ⊢; rw [if_pos e] at k; rw [if_pos k])
    rw [scalar hc p x h,scalar hc p x s] at d
    grind
  unfold low at i ⊢
  rw [if_neg e] at i ⊢
  grind

#print axioms greenExpr
end Band
