import SemigroupUnlimited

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

theorem unitEach (c b d e:R) : Each c b d e (unit R) :=
  posOf (fun o=>by rw [o.oneGet];exact zero_le_one)

namespace Killed
variable (p:Killed c b d e r W S₁) (hc:CompleteUnit R) (nw:Network c b d e W)
variable (rr:0≤r) (cp:0<c) (q:Potential c b d e r W U (unit R))
include p hc nw rr cp q
theorem firstMoment (o:Spot c b d e) (j:0≤t) : t*point S₁ o (unit R) t≤o.get U := by
  have y:=p.live hc nw rr cp o
  have i:=p.lifetimeAt hc nw rr cp q q (unitGraph hc _ _ _ _) (unitEach _ _ _ _) o
  have :=i.1 _ _ (Lower.step .start j (fun t' a z => y.dec t' t a z))
  grind

theorem massAfter (bd:Size c b d e B U) (i:0<B) :
    Size c b d e (1/2) (S₁ (2*B) (unit R)) := by
  apply ofSpot
  intro z
  have a:=p.firstMoment hc nw rr cp q z (show 0≤2*B by grind)
  have y:=p.positiveAt (unitReg _ _ _ _) (unitEach _ _ _ _) z (2*B)
  rw [pointPos _ _ _ (show 0<2*B by grind)] at a y
  have := (bd.atSpot z).2
  have f : z.get (S₁ (2*B) (unit R))≤1/2 := by
    apply (mul_le_mul_iff_of_pos_left i).mp
    grind
  exact ⟨by grind,f⟩

theorem half (bd:Size c b d e B U) (i:0<B) (o:Spot c b d e) (a:0≤t) :
    2*point S₁ o (unit R) (2*B+t)≤point S₁ o (unit R) t := by
  have h:0<2*B:=by grind
  have m:=p.massAfter hc nw rr cp q bd i
  have u:=((p.regular _ h).strong hc nw.lengths).reg hc
  have y:=(p.dominated u m o t).2
  rw [pointPos _ _ _ (show 0<2*B+t by grind),p.propagate _ _ h a o]
  by_cases k : 0<t
  · rw [pointPos S₁ o (S₁ (2*B) (unit R)) k] at y
    grind
  rw [show t=0 by grind,p.identity _ (p.regular _ h) o,pointZero,o.oneGet]
  have :=(m.atSpot o).2
  grind

theorem geometric (bd:Size c b d e B U) (i:0<B) (o:Spot c b d e) (n:Nat)
    (a:(n:R)*(2*B)≤t) : (2:R)^n*point S₁ o (unit R) t≤1 := by
  induction n generalizing t with
  | zero =>
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact ((p.live hc nw rr cp o).range t (by grind)).2
  | succ n ih =>
    rw [Semiring.natCast_succ] at a
    have u:=timeNN (show 0<2*B by grind) n
    have j:=p.half hc nw rr cp q bd i o (show 0≤t-2*B by grind)
    rw [show 2*B+(t-2*B)=t by grind] at j
    rw [Semiring.pow_succ,Semiring.mul_assoc]
    have m : (0:R)≤2^n := by
      have := DiskProof.powLinear (R:=R) n
      grind
    exact le_trans (mul_le_mul_of_nonneg_left j m) (ih (by grind))
end Killed
#print axioms Killed.geometric

end Stopped

