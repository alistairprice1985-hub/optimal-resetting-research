import StoppedDominated
import StoppedStage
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

structure Frame (c b d e r : R) (W : Arbor.Tree R) where
  comp : CompleteUnit R
  net : Network c b d e W
  charge : 0≤r
  seq : Arbor.Tree R → R → Nat → Arbor.Tree R
  start : ∀ A h,seq A h 0=A
  walk : ∀ A, RegTree c b d e A → ∀ h, Clock d r h → Track c b d e h⁻¹ r W (seq A h)

theorem frame (hc : CompleteUnit R) (a : Network c b d e W) (i : 0≤r) :
    Nonempty (Frame c b d e r W) := by
  classical
  have k (U : Arbor.Tree R) (h : R) :
      ∃ P, P 0=U ∧ (RegTree c b d e U → Clock d r h → Track c b d e h⁻¹ r W P) := by
    by_cases w : RegTree c b d e U ∧ Clock d r h
    · obtain ⟨P,y,z⟩:=trackExists a hc r (le_of_lt w.2.inv) w.1
      exact ⟨P,y,fun _ _ => z⟩
    exact ⟨fun _ => U,rfl,fun x y => False.elim (w ⟨x,y⟩)⟩
  exact ⟨⟨hc,a,i,fun U h => Classical.choose (k U h),
    fun U h => (Classical.choose_spec (k U h)).1,
    fun A t h j => (Classical.choose_spec (k A h)).2 t j⟩⟩

variable (D₀ : Frame c b d e r W)

theorem Frame.event {p : R → Prop} (D₀ : Frame c b d e r W) (N : Ultra R)
    (h : ∀ i, Clock d r i → p i) : N.ev p :=
  N.small _ (Clock.live D₀.comp D₀.net.lengths.2.2.1 D₀.charge h)

theorem unitReg (c b d e : R) : RegTree c b d e (unit R) :=
  ⟨regularC _,regularC _,regularC _,regularC _⟩

def Frame.panel (D₀ : Frame c b d e r W) (A : Arbor.Tree R) (h : R) := site (D₀.seq A h)
noncomputable def Frame.avg (D₀ : Frame c b d e r W) (N : Ultra R)
    (A : Arbor.Tree R) (t : R) := value N (fun h => D₀.panel A h (tick h t))

theorem Frame.trace (D₀ : Frame c b d e r W) (N : Ultra R)
    (p : RegTree c b d e A) : Trace N (D₀.panel A) (D₀.avg N A) := by
  obtain ⟨B,j,k⟩:=boundedTree p
  intro t _
  exact toValue D₀.comp N j (D₀.event N (fun h u =>
    (D₀.walk _ p h u).start u (le_of_lt j) (by rw [D₀.start];exact k) (tick h t)))
#print axioms Frame.trace

end Stopped
