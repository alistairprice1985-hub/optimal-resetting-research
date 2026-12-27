import SemigroupMedium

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

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

theorem Track.downAt (p : Track c b d e h⁻¹ r W P) (v:Clock d r h)
    (w : P 0=unit R) (o:Spot c b d e) (i j:Nat) (a:i≤j) : o.get (P j)≤o.get (P i) := by
  induction j with
  | zero => rw [show i=0 by omega];exact le_refl _
  | succ j ih =>
    by_cases m : i=j+1
    · rw [m];exact le_refl _
    exact le_trans (p.unitControl v w j o).2.2 (ih (by omega))

theorem Steps.interval (p : Steps c b d e C h P) (a:i≤j) :
    Close c b d e (C*duration h i j) (P j) (P i) := by
  induction j with
  | zero => rw [show i=0 by omega];exact identical rfl (by unfold duration;grind)
  | succ j ih =>
    by_cases m : i=j+1
    · rw [m];exact identical rfl (by unfold duration;grind)
    exact ((p j).chain (ih (by omega))).weaken
      (by unfold duration;rw [Semiring.natCast_succ];grind)

theorem Track.rateAt (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v:Clock d r h) (l:0≤B) (w : Size c b d e B (Q 0))
    (z : Acts c b d e r W (P 0) (Q 0)) (o:Spot c b d e) (i:Nat) :
    h*(o.get (Q (i+1))-2*r*B*h)≤o.get (P (i+1))-o.get (P i) ∧
    o.get (P (i+1))-o.get (P i)≤h*(o.get (Q (i+1))+2*r*B*h) := by
  obtain ⟨_,k⟩ := z h⁻¹
  have y := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind)
    v.charge) l) (le_of_lt v.pos)) (le_of_lt v.pos)
  have a := (((p.shift.mixIn p v.hc (-1)).mixIn q.shift v.hc (-h)).bounded v y
    (shiftZero p q v l w k) i).atSpot o
  rw [o.mixAt,o.mixAt] at a
  grind (ematch:=0)

def SwingAt (o:Spot c b d e) (P Q : Nat → Arbor.Tree R) (h ε C B:R) :=
  ∀ i j,i≤j →
    let z:=ε+C*duration h i j+B*(o.get (Q i)-o.get (Q j))
    o.get (P i)-z≤o.get (P j) ∧ o.get (P j)≤o.get (P i)+z

theorem swingAt (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    {P₁ : Nat → Arbor.Tree R} (t : Track c b d e h⁻¹ r W P₁) (v:Clock d r h)
    (w : Q 0=unit R) (z : -B≤a ∧ a≤B) (l : 0≤x)
    (k : Steps c b d e C h P₁)
    (m : Close c b d e x (mix (-a) (P 0) (Q 0)) (P₁ 0)) (o:Spot c b d e) :
    SwingAt o P Q h (2*x) C B := by
  intro i j r₀
  have u := (p.mixIn q v.hc (-a)).contract t v l m
  have y := u i o
  have y' := u j o
  rw [o.mixAt] at y y'
  have d₀ := q.downAt v w o i j r₀
  have d₁ : 0≤o.get (Q i)-o.get (Q j) := by grind
  have := mul_le_mul_of_nonneg_right z.1 d₁
  have := mul_le_mul_of_nonneg_right z.2 d₁
  have := k.interval r₀ o
  dsimp only
  grind (ematch:=0)

end Stopped

