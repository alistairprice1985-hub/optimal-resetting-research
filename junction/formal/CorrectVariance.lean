import RegModel
import CorrectBridge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Green Short.RI
variable {K L m t p q x w₀ : R} {w U V F : R → R}
theorem varianceCell (lo : 0 ≤ x) (hi : x ≤ m) (a : 0 ≤ w₀) (b : w₀ ≤ K) :
    0 ≤ 180*K^2*(w₀*t^2) - 60*K*(x*(x^3-m^2*x)+t*(-3*x^2*w₀+m^2*w₀))
      -(21*(-5*x^4*w₀)-30*m^2*(-3*x^2*w₀)+5*m^4*(-w₀)) := by
  have u := YLow.product lo lo hi hi
  have v := mul_nonneg (show 0 ≤ K-w₀ by grind)
    (mul_nonneg (sq_nonneg (a:=x)) (show 0 ≤ m^2-x^2 by grind))
  have h := mul_nonneg a (sq_nonneg (a:=6*K*t+3*x^2-m^2))
  grind

theorem variancePrim (hc : CompleteUnit R) (hl : 0 ≤ L)
    (a : Pr L U (fun x => -(w x*1))) (b : Pr L V (fun x => U x-0))
    (f : Pr L F (fun x => w x*V x*V x))
    (at0 : U 0=m) (atL : U L=0) (init : F 0=0)
    (c : ∀ x, Short.Vol.Inside L x → 0 ≤ U x ∧ U x ≤ m ∧ 0 ≤ w x ∧ w x ≤ K) :
    m^5 ≤ 45*K^2*F L := by
  have u2 := a.product a hc
  have u3 := u2.product a hc
  have u5 := u3.product u2 hc
  have v := b.product (u3.minus (a.scale hc (m^2)) hc) hc
  have q := ((u5.scale hc 21).minus (u3.scale hc (30*m^2)) hc).plus (a.scale hc (5*m^4)) hc
  have d := ((f.scale hc (180*K^2)).minus (v.scale hc (60*K)) hc).minus q hc
  have r := rise hc d (le_refl _) hl (le_refl _) (by
    intro x l u
    obtain ⟨s,t,i,j⟩ := c x ⟨l,u⟩
    have := varianceCell (t:=V x) s t i j
    unfold flux
    grind)
  rw [at0,atL,init] at r
  grind

theorem variance (s : Segment w L K) (p : R) :
    s.mass^5 ≤ 45*K^2*(s.A (s.green one) (s.green one)-2*p*s.B one one+p^2*s.mass) := by
  have hc := s.complete
  have wv := s.speed.variation
  have b := (s.greenD one).minus (Pr.const hc p) hc
  have h := ((jd hc wv (s.green one) (s.green one)).minus
    ((jd hc wv (s.green one) one).scale hc (2*p)) hc).plus
    ((jd hc wv one one).scale hc (p^2)) hc
  have v := b.reg hc
  have f := h.eq hc ((wv.mul v).mul v) (by
    intro x _
    unfold mult
    change w x*(s.green one).val x*(s.green one).val x-2*p*(w x*(s.green one).val x*1)+
      p^2*(w x*1*1)=_
    unfold Vol.wt
    grind)
  have z := variancePrim (K:=K) hc (le_of_lt s.len) (s.tailD one) b f
    (m:=s.mass) (by rw [s.tailL,massIdentity];rfl) (s.tailR one)
    (by rw [jzero hc wv (le_of_lt s.len),jzero hc wv (le_of_lt s.len),jzero hc wv (le_of_lt s.len)];grind)
    (by
      intro x i
      obtain ⟨a,c⟩ := i
      have l := s.revMass.range (a:=L-x) (by grind) (by grind)
      unfold Segment.reversed at l
      rw [show L-(L-x)=x by grind] at l
      exact ⟨l.1,l.2.2,s.nn x ⟨a,c⟩,s.upper x ⟨a,c⟩⟩)
  rw [←s.greenA one one,←s.oneA]
  rw [←s.oneA] at z
  exact z
#print axioms variance
end Correct
