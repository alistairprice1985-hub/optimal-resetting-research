import LensPulse
import OpticExponential
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Witness
variable {E : R → R}
theorem unitFlow (hc : CompleteUnit R) (l : 0≤s) (i : 0<sqn z) :
    ∃ F : R → C R, CP s F (fun t => z*F t) ∧ F 0=real 1 := by
  have c : Density s (fun _ => 1) := ⟨regularC 1,fun _ _ => le_refl _⟩
  obtain ⟨_,_,p⟩ := pulse hc c l
  obtain ⟨P,Q,m,u,v,_⟩ := p.flow (z*z)
  refine ⟨fun t => P t+recip z*Q t,?_,?_⟩
  · apply (m.position.plus (scale hc m.velocity (recip z)) hc).change
    intro t _ _
    rw [show Q t+recip z*(z*z*real 1*P t)=(z*recip z)*Q t+z*P t by
      rw [show recip z*(z*z*real 1*P t)=(z*recip z)*(z*P t) by apply Bridge.ext <;>simp <;>grind,
        recipMul i];apply Bridge.ext <;>simp <;>grind]
    apply Bridge.ext <;>simp <;>grind
  dsimp only;rw [u,v];apply Bridge.ext <;>simp <;>grind

theorem conserve (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (l : 0≤s) (h : 0<z.re) (p : CP s P (fun t => (real 0-real 2*z)*P t)) (i : P 0=real 1) :
    mag (P s)=E (-2*s*z.re) := by
  have a := expInt hc e ((Pr.ident (L:=s) hc).scale hc (4*z.re)) (by intro _ _;grind)
  obtain ⟨b,c,u,v,m⟩ := p
  have q := ((u.product u hc).plus (v.product v hc) hc).product a hc
  have k (t : R) (x : 0<t) (y : t<s) :
      flux (fun r => (P r).re*(P r).re+(P r).im*(P r).im)
        (fun r => E (4*z.re*r))
        (fun r => flux (fun r => (P r).re) (fun r => (P r).re) b b r+
          flux (fun r => (P r).im) (fun r => (P r).im) c c r)
        (fun r => E (4*z.re*r)*(4*z.re*1)) t=0 := by
    obtain ⟨j,o⟩ := m t x y
    simp only [flux]
    rw [←j,←o]
    simp only [mulRe,mulIm,subRe,subIm,realRe,realIm];grind
  have r := riseOpen hc q (le_refl _) l (le_refl _) (by
    intro t x y;rw [k t x y];exact le_refl _)
  have t := riseOpen hc (q.scale hc (-1)) (le_refl _) l (le_refl _) (by
    intro t x y;rw [k t x y];grind)
  rw [i,realRe,realIm,show 4*z.re*0=0 by grind,e.zero] at r t
  apply sq_eq (magNN _) (le_of_lt (e.pos _))
  have cancel (a b c:R) (p : 0<c) (i : a*c=b*c) : a=b := by
    have := congrArg (fun x => x*c⁻¹) i
    dsimp only at this
    rw [Semiring.mul_assoc,Semiring.mul_assoc,Field.mul_inv_cancel (show c≠0 by grind)] at this;grind
  apply cancel _ _ _ (e.pos (4*z.re*s))
  rw [magSq]
  have b₀ := e.add (-2*s*z.re+-2*s*z.re) (4*z.re*s)
  rw [show -2*s*z.re+-2*s*z.re+4*z.re*s=0 by grind,e.zero,e.add] at b₀
  grind

theorem phase (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (l : 0≤s) (h : 0<z.re) :
    ∃ F : R → C R, CP s F (fun t => real 2*z*F t) ∧ F s=real 1 ∧ mag (F 0)=E (-2*s*z.re) := by
  have i : 0<sqn (real 0-real 2*z) := by
    unfold sqn;simp only [subRe,subIm,mulRe,mulIm,realRe,realIm]
    have := mul_pos h h;have := sq_nonneg (a:=z.im);grind
  obtain ⟨P,p,q⟩ := unitFlow hc l i
  refine ⟨fun t => P (s-t),?_,?_,?_⟩
  · apply (reverse hc p).change
    intro t _ _;apply Bridge.ext <;>simp <;>grind
  · dsimp only;rw [show s-s=0 by grind,q]
  dsimp only;rw [show s-0=s by grind]
  exact conserve hc e l h p q
#print axioms phase
end Optical.Lens
