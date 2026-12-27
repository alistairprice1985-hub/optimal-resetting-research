import AsymRevThreshold
import AsymRevSpatial
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Short.Vol
variable {b c s : R}

/-- Every fixed interior junction position and every supercritical scaled length.
Both short-arm assignments are realized for every sufficiently large contrast.
The band location is free to differ between the two assignments. -/
theorem sharp (hc : CompleteUnit R) (hb : 0 < b) (h : 0 < c) (unit : b+c=1)
    (gap : 4*(b^2+c^2)<9*s^2) :
    ∃ H₀ : R, ∀ H, H₀ < H → 1 < H ∧ (∃ L, 0 < L ∧ H*L^2=s^2) ∧
      ∀ L, 0 < L → H*L^2=s^2 → Asym.Tie b c H L ∧ Tie b c H L := by
  obtain ⟨A,G,u,g,p,q,v⟩ := constants hb h unit gap
  let J := (3*b^2+c^2)/6
  have j : 6*J=3*b^2+c^2 := cancel _ (show (0:R)<6 by grind)
  have ja : A<J := by
    have := mul_pos hb hb
    apply (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp
    rw [u,j]; grind
  obtain ⟨F,N,Y,i,o,k⟩ := choose hb h p q ja v
  obtain ⟨C,S,t,kt⟩ := pairExists hc zero_lt_one (Band.speed R)
  obtain ⟨w,wb,wc,jw,a,e,f⟩ := road hc kt hb h unit Y
  have wa : w.A=A := by
    have d := w.angle
    rw [wb,wc] at d
    grind
  have wj : w.J=J := by grind
  rw [←wb,←wc,←wa,←wj] at i
  rw [←wj] at k
  obtain ⟨H₀,m⟩ := finiteThreshold hc i o k
  obtain ⟨H₁,l⟩ := Asym.sharp hc hb h unit gap
  obtain ⟨H₂,h₂,h₃⟩ : ∃ H₂, H₀≤H₂ ∧ H₁≤H₂ := by
    rcases (show H₀≤H₁ ∨ H₁≤H₀ from le_total) with z|z
    · exact ⟨H₁,z,le_refl _⟩
    exact ⟨H₀,le_refl _,z⟩
  refine ⟨H₂,?_⟩
  intro H hh
  obtain ⟨r,⟨x,hx,y⟩,z⟩ := m H (lt_of_le_of_lt h₂ hh)
  obtain ⟨_,l₀,l₁⟩ := l H (lt_of_le_of_lt h₃ hh)
  refine ⟨r,l₀,?_⟩
  intro L hl sL
  refine ⟨l₁ L hl sL,?_⟩
  obtain ⟨d,dw,dt,dY,da,dh,de⟩ := z x hx y
  have uL : d.L=L := by rw [dw.L,da,lengthEq hx hl r y sL g]
  rw [←wb,←wc]
  apply tie hc dw dt t e f dY uL dh
  intro near lo
  rw [wb,wc] at lo
  apply de
  · have cap := cancel (1:R) (show (0:R)<6 by grind)
    apply (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp
    rw [cap]; grind
  apply (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp
  rw [jw]; grind

#print axioms sharp
end Asym.Rev
