import StoppedFrame
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}

variable {N : Ultra R}

variable {D₀ : Frame c b d e r W}

theorem tickZero (hc : CompleteUnit R) (k : 0<h) : tick h 0=0 := by
  have z : AtStep h 0 0:=by unfold AtStep;rw [Semiring.natCast_zero];grind
  exact Nat.eq_zero_of_le_zero ((tickAt hc k (le_refl _)).mono z k (le_refl _))

theorem Frame.origin (D₀ : Frame c b d e r W) (N : Ultra R) (u : RegTree c b d e U) :
    D₀.avg N U 0=U.back 0 := by
  apply (D₀.trace N u 0 (le_refl _)).equal (Lim.const N (U.back 0))
  apply D₀.event
  intro h q
  unfold Frame.panel site
  rw [tickZero D₀.comp q.pos,D₀.start]

theorem Frame.live (D₀ : Frame c b d e r W) (N : Ultra R) : Decay (D₀.avg N (unit R)) := by
  have g:=D₀.trace N (unitReg c b d e)
  constructor
  · intro x y a t
    have i:=le_trans a t
    apply (g _ i).le (g _ a)
    apply D₀.event
    intro h q
    exact (D₀.walk _ (unitReg _ _ _ _) h q).down q (D₀.start _ _) _ _
      ((tickAt D₀.comp q.pos a).mono (tickAt D₀.comp q.pos i) q.pos t)
  intro x a
  have k h (q : Clock d r h) := (D₀.walk _ (unitReg _ _ _ _) h q).alive q (D₀.start _ _) (tick h x)
  exact ⟨(Lim.const N 0).le (g _ a) (D₀.event N (fun _ q => (k _ q).1)),
    (g _ a).le (Lim.const N 1) (D₀.event N (fun _ q => (k _ q).2))⟩

theorem Frame.cut (D₀ : Frame c b d e r W) (N : Ultra R)
    (u : RegTree c b d e U) (w : Size c b d e B U) (a : 0≤t) :
    -(B*D₀.avg N (unit R) t)≤D₀.avg N U t ∧
    D₀.avg N U t≤B*D₀.avg N (unit R) t := by
  have f:=D₀.trace N u t a
  have g:=(Lim.const N B).mul (D₀.trace N (unitReg c b d e) t a)
  have k h (q : Clock d r h) := (D₀.walk _ u h q).dominated (D₀.walk _ (unitReg _ _ _ _) h q) q
    (D₀.start _ _) (B:=B) (by rw [D₀.start];exact w) (tick h t)
  have n:= (Lim.const N 0).sub g
  rw [show 0-B*D₀.avg N (unit R) t= -(B*D₀.avg N (unit R) t) by grind] at n
  refine ⟨n.le f (D₀.event N ?_), f.le g (D₀.event N (fun _ q => (k _ q).2))⟩
  intro h q
  rw [show (0:R)-B*D₀.panel (unit R) h (tick h t)= -(B*D₀.panel (unit R) h (tick h t)) by grind]
  exact (k h q).1
#print axioms Frame.cut

end Stopped
