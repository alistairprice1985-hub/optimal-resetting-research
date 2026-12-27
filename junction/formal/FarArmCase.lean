import FarArmTaylor
import FarArmRates
import ContrastHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Arbor Short.RI Short.Vol
variable {W₁ W₂ U₁ U₂ V₁ V₂ : Arbor.Tree R}
variable {F₁ F₂ : R → R}
variable {m : Nat→R→R} {v₀ : R → YLow.Jet R}

open Prism.JunctionLink
structure Data (E : R→R) (δ h z p d e : R) (Y : R→R) : Prop where
  rate : 0<z ∧ δ≤z^2 ∧ z^2≤384
  pos : 0≤d ∧ 0≤e
  split : -1≤p ∧ p≤1
  long : 1≤h*d ∨ 1≤h*e
  fitted : Fits E p d e h Y
  touch : estimate Y (z^2) (δ/2)

theorem prepare (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (hp : 0<h) (l : 0<δ) (m₀ : Medium w₀ w₁ w₂ b c d e (1+h))
    (p : CurveData m₀ hc v₀) (w : h⁻¹≤d ∨ h⁻¹≤e)
    (i : δ≤r) (j : r≤384) (a : (v₀ r).d=0) (k : (v₀ r).dd≤0) :
    ∃ z Y,Data E δ h z (2*b-1) d e Y := by
  obtain ⟨q,u,v⟩:=m₀.floor
  obtain ⟨u₀,u₁,u₂,u₃,u₄⟩:=m₀.lengths
  have y:=graph q u₀ u₁ u₂ u v u₃ u₄
  obtain ⟨s⟩:=y.family hc
  have data : Physical c b d e (oriented b c w₀ w₁ w₂) (fun _ : Nat=>Short.val v₀) :=
    fromMean y hc (fun _ h =>(p.spatial _ (le_of_lt h) _).mpr rfl)
  have tr : Sums s.moment:=⟨s.ladder hc 3,
    fun n x hx=>((s.series _ hx).nn hc hx (n+1)).2.2.1 0 ⟨le_refl _,u₃⟩,
    fun n _ hx=>BarrierCap.hitNN hc u₃ s n hx⟩
  obtain ⟨z,z₀,e₁⟩:=DiskProof.positiveRoot hc (lt_of_lt_of_le l i)
  refine ⟨z,loadAt s.moment,⟨z₀,by grind,by grind⟩,⟨u₃,u₄⟩,⟨by grind,by grind⟩,?_,
    fit hc e₀ m₀ hp s,?_⟩
  · have o :=Field.mul_inv_cancel (show h≠0 by grind)
    rcases w with w|w
    · left; have :=mul_le_mul_of_nonneg_left w (le_of_lt hp);grind
    right;have :=mul_le_mul_of_nonneg_left w (le_of_lt hp);grind
  rw [e₁]
  exact expansion hc tr p.curve (by grind) (by grind) j a k (s.renewal hc data)
#print axioms prepare

end FarArm

