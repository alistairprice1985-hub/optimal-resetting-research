import StoppedContraction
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

theorem sizeUnit (c b d e : R) : Size c b d e 1 (unit R) :=
  ⟨by intro;intro;change -1≤(1:R) ∧ (1:R)≤1;grind,by intro;intro;change -1≤(1:R) ∧ (1:R)≤1;grind,
    by intro;intro;change -1≤(1:R) ∧ (1:R)≤1;grind,by intro;intro;change -1≤(1:R) ∧ (1:R)≤1;grind⟩

theorem Track.alive (p : Track c b d e h⁻¹ r W P) (v : Clock d r h)
    (w : P 0=unit R) (n : Nat) : 0≤site P n ∧ site P n≤1 := by
  have t : Each c b d e (P 0):=by
    rw [w];exact ⟨fun _ _ => zero_le_one,fun _ _ => zero_le_one,
      fun _ _ => zero_le_one,fun _ _ => zero_le_one⟩
  have i:=p.pos v.hc v.base v.charge v.cap v.inv t n
  have j:=p.bounded v zero_le_one (by rw [w];exact sizeUnit _ _ _ _) n
  exact ⟨i.2.2.1 0 ⟨le_refl _,v.base⟩,(j.k 0 ⟨le_refl _,v.base⟩).2⟩

theorem defect (p : within L 1 f) : Nonneg L (pair (-1) (fun _=>1) f) := by
  intro x i;have :=p x i;unfold pair;grind

theorem Track.down (p : Track c b d e h⁻¹ r W P) (v : Clock d r h)
    (w : P 0=unit R) (i j : Nat) (a : i≤j) : site P j≤site P i := by
  have m (n) : site P (n+1)≤site P n := by
    have k:=p.bounded v zero_le_one (by rw [w];exact sizeUnit _ _ _ _) 1
    have q : Each c b d e (mix (-1) (P 0) (P (0+1))) := by
      rw [w];exact ⟨defect k.t,defect k.j,defect k.k,defect k.a⟩
    have l:=(p.mixIn p.shift v.hc (-1)).pos v.hc v.base v.charge v.cap v.inv q n
    have t:=l.2.2.1 0 ⟨le_refl _,v.base⟩
    dsimp only [mix,pair] at t
    unfold site;grind
  induction j with
  | zero => rw [show i=0 by omega];exact le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact le_refl _
    exact le_trans (m j) (ih (by omega))
#print axioms Track.down

end Stopped
