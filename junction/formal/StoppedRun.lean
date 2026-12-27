import StoppedLinear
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

theorem trackExists (p : Network c b d e W) (hc : CompleteUnit R)
    (r : R) (hs : 0≤s) (u : RegTree c b d e U) :
    ∃ P, P 0=U ∧ Track c b d e s r W P := by
  classical
  let D := {V : Arbor.Tree R // RegTree c b d e V}
  have step (X : D) : ∃ Y : D, ∃ H, Equation c b d e s W (feed s r X.val) Y.val H := by
    obtain ⟨V,H,t⟩:=p.solve hc hs (feedReg X.property s r)
    exact ⟨⟨V,t.reg hc⟩,H,t⟩
  let Z : Nat → D := Nat.rec (motive:=fun _ => D) ⟨U,u⟩ (fun _ x => Classical.choose (step x))
  exact ⟨fun n => (Z n).val,rfl,fun n => Classical.choose_spec (step (Z n))⟩

theorem refuelPos (p : Nonneg L f) (u : 0≤v) (i : 0≤r) (j : r≤s) :
    Nonneg L (refuel s r v f) := by
  intro x a
  have :=mul_nonneg (show 0≤s-r by grind) (p x a)
  have :=mul_nonneg i u
  unfold refuel;grind

theorem Track.pos (p : Track c b d e s r W P) (hc : CompleteUnit R)
    (l : 0≤d) (i : 0≤r) (j : r≤s) (a : 0<s) (w : Each c b d e (P 0)) (n : Nat) :
    Each c b d e (P n) := by
  induction n with
  | zero => exact w
  | succ n ih =>
    obtain ⟨x,y,z,v⟩:=ih
    have t : 0≤(P n).back 0 := z 0 ⟨le_refl _,l⟩
    obtain ⟨_,q⟩:=p n
    exact q.pos hc a ⟨refuelPos x t i j,refuelPos y t i j,refuelPos z t i j,refuelPos v t i j⟩
#print axioms trackExists

end Stopped
