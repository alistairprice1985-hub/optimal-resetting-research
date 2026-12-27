import RippleKernel
import ClearCos

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

def test (E : R → R) (z x : R) := E (-(z*x))

theorem testPr (hc : CompleteUnit R) (e₀ : Exponential E) (hz : 0<z) (L : R) :
    Pr L (test E z) (fun x => (-z)*test E z x) := by
  have h := (Arbor.primitiveRev (Clear.exponential hc e₀ hz L).value hc).scale hc (E (-(z*L)))
  have q (x : R) : E (-(z*L))*E (z*(L-x))=test E z x := by
    rw [←e₀.add,show -(z*L)+z*(L-x)= -(z*x) by grind];rfl
  unfold Arbor.rev at h
  rw [show (fun x => E (-(z*L))*E (z*(L-x)))=test E z by funext x;exact q x,
    show (fun x => E (-(z*L))* -(z*E (z*(L-x))))=(fun x => (-z)*test E z x) by
      funext x; rw [←q x];grind] at h
  exact h

noncomputable def lap (E : R → R) (L z : R) (F : R → R) :=
  z*I (fun x => F x*test E z x) L

theorem lapAdd (hc : CompleteUnit R) (e₀ : Exponential E) (hz : 0<z) (hl : 0≤L)
    (a : Reg L F) (b : Reg L G) :
    lap E L z (fun x => F x+G x)=lap E L z F+lap E L z G := by
  have h := (testPr hc e₀ hz L).reg hc
  have d := (a.mul h).addI (b.mul h) hc (endpoint hl)
  unfold wt at d
  unfold lap
  rw [show (fun x => (F x+G x)*test E z x)=(fun x => F x*test E z x+G x*test E z x) by
    funext;grind,d]
  grind

theorem lapScale (hc : CompleteUnit R) (e₀ : Exponential E) (hz : 0<z) (hl : 0≤L)
    (a : Reg L F) (c : R) :
    lap E L z (fun x => c*F x)=c*lap E L z F := by
  have h := (testPr hc e₀ hz L).reg hc
  have d := (a.mul h).scaleI hc c (endpoint hl)
  unfold wt at d
  unfold lap
  rw [show (fun x => c*F x*test E z x)=(fun x => c*(F x*test E z x)) by funext; grind,
    d]
  grind

theorem lapInterval (hc : CompleteUnit R) (e₀ : Exponential E) (hz : 0<z)
    (l : Inside L a) (u : Inside L b) :
    lap E L z (fun x => stepAt a x-stepAt b x)=test E z a-test E z b := by
  have p := testPr hc e₀ hz L
  have q := p.reg hc
  have s := p.eqn a l
  have t := p.eqn b u
  rw [q.scaleI hc _ l] at s
  rw [q.scaleI hc _ u] at t
  have c : Reg L (wt (stepAt a) (test E z)) := (ofBV (stepBV L a)).mul q
  have d : Reg L (wt (stepAt b) (test E z)) := (ofBV (stepBV L b)).mul q
  unfold lap
  rw [show (fun x => (stepAt a x-stepAt b x)*test E z x)=
      (fun x => wt (stepAt a) (test E z) x-wt (stepAt b) (test E z) x) by
      funext;unfold wt;grind,c.subI d hc (endpoint (le_trans l.1 l.2)),stepI hc q l,stepI hc q u]
  grind

theorem testPow (e₀ : Exponential E) (z s : R) (n : Nat) :
    test E z ((n:R)*s)=(test E z s)^n := by
  unfold test
  induction n with
  | zero => rw [Semiring.natCast_zero,show -(z*(0*s))=0 by grind,e₀.zero,Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.natCast_succ,show -(z*(((n:R)+1)*s))= -(z*((n:R)*s))+ -(z*s) by grind,
      e₀.add,ih,Semiring.pow_succ]

end Ripple

