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


theorem impulse (v : Clock d r h) (w : within L B g) (a : -B≤z ∧ z≤B) :
    within L (h⁻¹*(2*r*B*h*h))
      (pair (-h) (pair (-1) f (pair (-1) f g)) (refuel h⁻¹ r z g)) := by
  have k : h⁻¹*h=1:=Field.inv_mul_cancel (by have :=v.pos;grind)
  have m:=mul_nonneg v.charge (le_of_lt v.pos)
  intro x t
  obtain ⟨p,q⟩:=w x t
  have i:=mul_le_mul_of_nonneg_left (show -2*B≤g x-z by grind) m
  have j:=mul_le_mul_of_nonneg_left (show g x-z≤2*B by grind) m
  unfold pair refuel
  have := congrArg (fun u => u*(g x)) k
  have := congrArg (fun u => u*(r*B*h)) k
  dsimp only at *
  grind (ematch := 0)

theorem shiftZero (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (l : 0≤B) (w : Size c b d e B (Q 0))
    (z : Equation c b d e h⁻¹ W (mix (-1) (feed h⁻¹ r (P 0)) (Q 0)) (P 0) H) :
    Size c b d e (2*r*B*h*h) (mix (-h) (mix (-1) (P 1) (P 0)) (Q 1)) := by
  obtain ⟨_,i⟩:=p 0
  obtain ⟨_,j⟩:=q 0
  have k:=combine (combine i z v.hc (-1)) j v.hc (-h)
  have g:=w.k 0 ⟨le_refl _,v.base⟩
  have y : 0≤2*r*B*h*h:=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind) v.charge) l)
      (le_of_lt v.pos)) (le_of_lt v.pos)
  exact sizeMajor k v.hc v.inv y ⟨impulse v w.t g,impulse v w.j g,impulse v w.k g,
    impulse v w.a g⟩

theorem Track.rate (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (l : 0≤B) (w : Size c b d e B (Q 0))
    (z : Equation c b d e h⁻¹ W (mix (-1) (feed h⁻¹ r (P 0)) (Q 0)) (P 0) H) (n : Nat) :
    h*(site Q (n+1)-2*r*B*h)≤site P (n+1)-site P n ∧
    site P (n+1)-site P n≤h*(site Q (n+1)+2*r*B*h) := by
  have y : 0≤2*r*B*h*h:=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind) v.charge) l)
      (le_of_lt v.pos)) (le_of_lt v.pos)
  have k:=(((p.shift.mixIn p v.hc (-1)).mixIn q.shift v.hc (-h)).bounded v y
    (shiftZero p q v l w z) n).k 0 ⟨le_refl _,v.base⟩
  unfold site
  dsimp only [mix,pair] at k
  grind (ematch := 0)
#print axioms Track.rate

end Stopped
