import SemigroupCost
import SemigroupStep

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem timeNN (p : 0<h) (i:Nat) : 0≤(i:R)*h := mul_nonneg (by grind) (le_of_lt p)

theorem cross (p : Track c b d e h⁻¹ r W P) (q : Track c b d e l⁻¹ r W Q)
    (clk : Clock d r h) (o : Budget r C B τ h l)
    (ip : Steps c b d e C h P) (iq : Steps c b d e C l Q)
    (eq : P 0=Q 0) (i j : Nat) :
    Close c b d e (tariff r C B τ h l ((i:R)*h) ((j:R)*l)) (P i) (Q j) := by
  have pn := timeNN o.west
  have qn := timeNN o.east
  induction i generalizing j with
  | zero =>
    rw [eq]
    apply (iq.axis j).flip.weaken
    have := (o.major (pn 0) (qn j)).2.1
    rw [Semiring.natCast_zero,Semiring.zero_mul] at this ⊢
    grind
  | succ i ih =>
    induction j with
    | zero =>
      rw [←eq]
      apply (ip.axis (i+1)).weaken
      have := (o.major (pn (i+1)) (qn 0)).1
      rw [Semiring.natCast_zero,Semiring.zero_mul] at this ⊢
      grind
    | succ j jh =>
      have p₀ := ih (j+1)
      obtain ⟨_,a⟩ := p i
      obtain ⟨_,b⟩ := q j
      have g := (o.major (pn (i+1)) (qn (j+1))).2.2
      have eq₁ : ((i+1:Nat):R)*h=(i:R)*h+h := by rw [Semiring.natCast_succ];grind
      have eq₂ : ((j+1:Nat):R)*l=(j:R)*l+l := by rw [Semiring.natCast_succ];grind
      rw [eq₁] at jh g ⊢
      rw [eq₂] at p₀ g ⊢
      apply crossStep a b clk.hc clk.inv (inv_pos_iff.mpr o.east) o.rate clk.base (ip i) (iq j)
        p₀ jh (o.compare _ _) (le_of_lt (mul_pos o.amp o.west))
        (le_of_lt (mul_pos o.amp o.east)) g
      rw [show C*h+C*l=C*(h+l) by grind,←Semiring.mul_assoc (2*r)]
      exact o.balance _ _

#print axioms cross
end Stopped
