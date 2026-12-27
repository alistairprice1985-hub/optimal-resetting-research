import CorrectQuad
import CorrectProduct
import RegSlopes
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
open Short.Vol
variable {N S O H : R → R → R} {Q : R → Jet R}
variable {σ : Kernel (1:R)} {τ : Kernel c}
theorem fromPath (hc : CompleteUnit R) (bp : 0<b)
    (p : Path b c σ τ N S O H) (z : Matches b c N S H P X Y U) :
    ∃ W A, PathParts b c c P X Y U W A ∧ PathParts b c 1 P Y X U W A ∧
    b^2+c^2≤6*A 1 ∧ 1≤360*A 2 ∧
    1≤6*(X 0).d ∧ (3*b^2+c^2)*c≤6*(Y 0).d := by
  have t := p.last
  have j := p.length
  have x : Inside 1 b := ⟨p.first,by grind⟩
  have y : Inside c c := endpoint (le_of_lt t)
  let l := coeff σ.op (mono 1) b
  let r := coeff τ.op (mono 1) c
  let a := (b*c)⁻¹
  have l0 : l 0=b := sinInit σ b
  have r0 : r 0=c := sinInit τ c
  have l1 : b^3 ≤ 6*l 1 := s1 σ b x
  have r1 : c^3 ≤ 6*r 1 := s1 τ c y
  have l2 : b^5 ≤ 120*l 2 := s2 σ b x
  have r2 : c^5 ≤ 120*r 2 := s2 τ c y
  have u := mul_pos bp t
  have ea : a*(b*c)=1 := Field.inv_mul_cancel (by grind)
  obtain ⟨W,e,k,w⟩ := buildProduct hc (p.full.sin.entire x) (p.suffix.sin.entire y)
     (inv_pos_iff.mpr u) (p.full.sin.represent hc p.full.cos x) (p.suffix.sin.represent hc p.suffix.cos y)
  let A := fun i => a*con l r i
  have a0 : A 0=1 := by unfold A;rw [con,l0,r0,ea]
  have a1 : b^2+c^2 ≤ 6*A 1 := by
    have i := mul_le_mul_of_nonneg_right l1 (le_of_lt t)
    have v := mul_le_mul_of_nonneg_left r1 (le_of_lt bp)
    apply (mul_le_mul_iff_of_pos_left u).mp
    have h : A 1=a*(b*r 1+l 1*c) := by simp only [A,con,shift,l0,r0]
    rw [h,show b*c*(6*(a*(b*r 1+l 1*c)))=6*(a*(b*c))*(b*r 1+l 1*c) by grind,ea]
    grind
  have a2 : 1≤360*A 2 := by
    have h : A 2=a*(b*r 2+l 1*r 1+l 2*c) := by simp only [A,con,shift,l0,r0];grind
    rw [h];exact unitQuad bp t j l1 r1 l2 r2
  have h0 : 1 ≤ 12*A 1 := by
    have := sq_nonneg (a:=b-c)
    rw [show c=1-b by grind] at this a1
    grind
  have m (r : R) (l : 0≤r) : (U r).v=b*c*(W r).v := by
    rw [(z.identify r l).2.2.2,w r l]
    have v := Field.mul_inv_cancel (a:=b*c) (by grind)
    rw [←Semiring.mul_assoc,v,Semiring.one_mul]
  obtain ⟨i₀,i₁,j₀,j₁,_,_⟩ := Short.Angle.initial hc p z
  refine ⟨W,A,⟨bp,t,t,z.mean,z.factors.s,z.factors.v,j₀,m,e,k,a0,h0⟩,
    ⟨bp,t,zero_lt_one,z.mean,z.factors.v,z.factors.s,i₀,m,e,k,a0,h0⟩,a1,a2,?_,?_⟩
  · rw [i₁]
    have h : (1:R)^3≤6*Short.Angle.sine σ 1 := s1 σ 1 (endpoint zero_le_one)
    rwa [Semiring.one_pow] at h
  rw [j₁]
  have v : b^2 ≤ 2*Short.Angle.cosine σ b := c1 σ b x
  have := mul_le_mul_of_nonneg_right v (le_of_lt t)
  change c^3 ≤ 6*Short.Angle.sine τ c at r1
  grind
#print axioms fromPath
end Correct
