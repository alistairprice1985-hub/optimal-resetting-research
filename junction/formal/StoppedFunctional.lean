import StoppedValues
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


open Short.RI.Occ
variable {w₀ w₁ w₂ : R → R} {E₀ E₁ E₂ : Obs R}

theorem pairReg (p : Reg L f) (q : Reg L g) (a : R) : Reg L (pair a f g) :=
  p.add (q.scale _)

theorem mixReg (p : RegTree c b d e U) (q : RegTree c b d e V) (a : R) :
    RegTree c b d e (mix a U V) :=
  ⟨pairReg p.trunk q.trunk _,pairReg p.bridge q.bridge _,pairReg p.back q.back _,
    pairReg p.side q.side _⟩

theorem zeroPair (L : R) (f : R → R) : within L 0 (pair (-1) f f) := by
  intro x _
  unfold pair
  grind

theorem matchTrack (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (k : P 0=Q 0) (n : Nat) : site P n=site Q n := by
  have :=p.near q v (le_refl 0) (by
    rw [k]; exact ⟨zeroPair _ _,zeroPair _ _,zeroPair _ _,zeroPair _ _⟩) n
  grind

theorem Frame.affine (D₀ : Frame c b d e r W) (N : Ultra R) (i : 0≤t)
    (p : RegTree c b d e U) (q : RegTree c b d e V) (a : R) :
    D₀.avg N (mix a U V) t = D₀.avg N U t+a*D₀.avg N V t := by
  have y:=mixReg p q a
  apply (D₀.trace N y t i).equal ((D₀.trace N p t i).add ((Lim.const N a).mul (D₀.trace N q t i)))
  apply D₀.event
  intro h v
  exact matchTrack (D₀.walk _ y h v)
    ((D₀.walk _ p h v).mixIn (D₀.walk _ q h v) v.hc a) v
    (by rw [D₀.start,D₀.start,D₀.start]) (tick h t)

theorem Frame.positive (D₀ : Frame c b d e r W) (N : Ultra R) (i : 0≤t)
    (p : RegTree c b d e U) (a : Each c b d e U) : 0≤D₀.avg N U t := by
  apply (Lim.const N 0).le (D₀.trace N p t i)
  apply D₀.event
  intro h v
  exact ((D₀.walk _ p h v).pos v.hc v.base v.charge v.cap v.inv
    (by rw [D₀.start];exact a) (tick h t)).2.2.1 0 ⟨le_refl _,v.base⟩
#print axioms Frame.affine
#print axioms Frame.positive

end Stopped
