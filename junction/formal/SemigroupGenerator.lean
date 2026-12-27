import SemigroupCompose
import StoppedImpulse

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

def Acts (c b d e r:R) (W U V : Arbor.Tree R) :=
  ∀ s:R,∃ H, Equation c b d e s W (mix (-1) (feed s r U) V) U H

def Derivative (D₀ : Frame c b d e r W) (N : Ultra R) (U V:Arbor.Tree R) :=
  ∀ ε:R,0<ε → thin (fun t => Close c b d e (t*ε) (D₀.flow N t U) (mix t U V))

theorem initialMotion (D₀ : Frame c b d e r W) (a : Strong c b d e U) (p : 0<ε) :
    ∃ C,0<C ∧ ∀ h, Clock d r h → ∀ i:Nat,
    Close c b d e (2*ε+C*((i:R)*h)) (D₀.seq U h i) U := by
  obtain ⟨V,H,J,w,u⟩ := a ε p
  obtain ⟨C,m,k⟩ := w.steps D₀
  refine ⟨C,m,?_⟩
  intro h z i
  have g := (D₀.walk _ (a.reg D₀.comp) _ z).contract (D₀.walk _ (w.reg D₀.comp).1 _ z)
    z (le_of_lt p) (by rw [D₀.start,D₀.start];exact u) i
  have y := (k h z).axis i
  rw [D₀.start] at y
  exact ((g.chain y).chain u.flip).weaken (by grind)

theorem derivativeStep (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (l : 0≤B) (w : Size c b d e B (Q 0))
    (z : Acts c b d e r W (P 0) (Q 0))
    (small : Close c b d e α (Q (i+1)) (Q 0)) (u : α+2*r*B*h≤ε) (o:Spot c b d e) :
    -(h*ε) ≤ o.get (P (i+1))-o.get (P i)-h*o.get (Q 0) ∧
      o.get (P (i+1))-o.get (P i)-h*o.get (Q 0) ≤ h*ε := by
  obtain ⟨_,k⟩ := z h⁻¹
  have y : 0≤2*r*B*h*h:=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind) v.charge) l)
      (le_of_lt v.pos)) (le_of_lt v.pos)
  have j := (((p.shift.mixIn p v.hc (-1)).mixIn q.shift v.hc (-h)).bounded v y
    (shiftZero p q v l w k) i).atSpot o
  rw [o.mixAt,o.mixAt] at j
  have := mul_le_mul_of_nonneg_left (small o).1 (le_of_lt v.pos)
  have := mul_le_mul_of_nonneg_left (small o).2 (le_of_lt v.pos)
  have := mul_le_mul_of_nonneg_left u (le_of_lt v.pos)
  grind

theorem derivativeSum (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (l : 0≤B) (w : Size c b d e B (Q 0))
    (z : Acts c b d e r W (P 0) (Q 0))
    (small : ∀ j:Nat, (j:R)*h≤t → Close c b d e α (Q j) (Q 0))
    (u : α+2*r*B*h≤ε) (n:Nat) (y:(n:R)*h≤t) :
    Close c b d e ((n:R)*h*ε) (P n) (mix ((n:R)*h) (P 0) (Q 0)) := by
  intro o
  rw [o.mixAt]
  induction n with
  | zero => grind
  | succ n ih =>
    have k := derivativeStep p q v l w z (small _ y) u o
    rw [Semiring.natCast_succ] at y ⊢
    have := ih (by have := v.pos;grind)
    grind

end Stopped
