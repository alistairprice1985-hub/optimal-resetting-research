import BarrierCapData
import RegSign
import ArborSolution
import FixedBaseArith

/-! Comparison at zero and an absolute lower bound at the mass scale
    for two short, balanced reflecting arms. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments Arbor
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {b c d e r s K L m : R} {w w₀ w₁ w₂ f : R → R}

namespace Fixed

theorem loadLower {a : Short.RI.Segment w L K} (p : Short.RI.Solver a) (hr : 0 ≤ r) :
    I w L ≤ (1+r*(L*I w L))*(p.model.X r).v := by
  have u := BarrierCap.armCap p.model a.complete
    (by rw [p.atZero]; exact a.massPositive) (le_refl _)
  have h : p.model.mass ≤ (1+r*(L*a.mass))*(p.model.X r).v := (u.capped r hr).2
  rw [p.atZero] at h
  exact h

/-- Lower envelope of the actual mean on a positive rate. -/
theorem floorMean (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (a : Short.RI.Segment w₁ d K) (v : Short.RI.Segment w₂ e K) (hr : 0 < r)
    (sol : Short.RI.Mean w₀ w₁ w₂ b c d e r m) :
    ∃ x y, 0 < x ∧ 0 < y ∧ I w₁ d ≤ (1+r*(d*I w₁ d))*x ∧
      I w₂ e ≤ (1+r*(e*I w₂ e))*y ∧
      I (I w₀) 1+x+c*y+r*(b*c)*x*y ≤ m := by
  obtain ⟨hb,hl,hunit,_,_⟩ := g.lengths
  obtain ⟨C,S,A,B,P,T,V,W,h,j⟩ := regPath hc g.floor.1 hb hl hunit
  obtain ⟨p⟩ := solverExists a
  obtain ⟨q⟩ := solverExists v
  have nn := le_of_lt hr
  have hx : 0 < (p.model.X r).v := p.rhoPositive nn
  have hy : 0 < (q.model.X r).v := q.rhoPositive nn
  refine ⟨_,_,hx,hy,loadLower p nn,loadLower q nn,?_⟩
  have eq := Short.RI.only hc g.floor.1 a v hb hl hunit nn sol
    (Short.RI.solution p q hc hb hl hunit h j nn)
  obtain ⟨i,_,l,_,o,_⟩ := Short.Angle.initial hc h j
  have a₀ := BarrierCap.nondecreasing j.mean.diff hc (le_refl _) hr
    (fun _ t => (j.mean.pos _ t).1)
  have a₁ := BarrierCap.pathRise hc j.factors.s (le_refl _) hr
  have a₂ := BarrierCap.pathRise hc j.factors.v (le_refl _) hr
  have a₃ := BarrierCap.pathRise hc j.factors.w (le_refl _) hr
  change (P 0).v ≤ (P r).v at a₀
  rw [j.regOrigin hc h.full] at a₀
  rw [i] at a₁
  rw [l] at a₂
  rw [o] at a₃
  have v₁ := mul_le_mul_of_nonneg_right a₁ (le_of_lt hx)
  have v₂ := mul_le_mul_of_nonneg_right a₂ (le_of_lt hy)
  have v₃ := mul_le_mul_of_nonneg_right a₃ (le_of_lt (mul_pos hr (mul_pos hx hy)))
  rw [eq]
  simp only [val,profile,YLow.mean,YLow.interval,junction,YLow.add,times,rate]
  grind

end Fixed

/-- The factor 128/25 follows before rounding the two arm contributions. -/
theorem balancedSharp (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0 < d) (xe : 0 < e) (dsmall : 64*d ≤ b*c) (esmall : 64*e ≤ b*c)
    (a1 : 64*d*I w₁ d ≤ b*c*I w₂ e) (a2 : 64*c*e*I w₂ e ≤ b*c*I w₁ d)
    (sp : 0 < s) (scale : 8*s*(I w₁ d+c*I w₂ e)*d*e=b*c)
    (sol : ∀ r, 0 ≤ r → Short.RI.Mean w₀ w₁ w₂ b c d e r (f r)) :
    (∀ t, 0 < t → t ≤ s → f 0 < f t) ∧
    128*(I w₁ d+c*I w₂ e) ≤ 25*(f s-I (I w₀) 1) ∧
    f 0=I (I w₀) 1+I w₁ d+c*I w₂ e := by
  let u : Short.RI.Segment w₁ d K := ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩
  let v : Short.RI.Segment w₂ e K := ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩
  obtain ⟨hb,hl,hunit,_,_⟩ := g.lengths
  have p : 0 < b*c := by grind
  have ja : 0 < I w₁ d := u.massPositive
  have jb : 0 < I w₂ e := v.massPositive
  have zero : f 0=I (I w₀) 1+I w₁ d+c*I w₂ e :=
    Short.RI.only hc g.floor.1 u v hb hl hunit (le_refl _) (sol _ (le_refl _))
      (Short.RI.originMean hc g.floor.1 u v hb hl hunit)
  refine ⟨?_,?_,zero⟩
  · intro t ht ts
    obtain ⟨x,y,hx,hy,a,z,k⟩ := Fixed.floorMean hc g u v ht (sol t (le_of_lt ht))
    have h := Fixed.above p hl xd xe ja jb a1 a2 scale ht ts hx hy a z
    grind
  obtain ⟨x,y,hx,hy,a,z,k⟩ := Fixed.floorMean hc g u v sp (sol s (le_of_lt sp))
  have h := Fixed.anchor p hl (by grind) xd xe ja jb dsmall esmall a1 a2 sp scale
    (le_of_lt hx) (le_of_lt hy) a z
  have j := mul_pos hl hy
  grind

theorem balanced (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0 < d) (xe : 0 < e) (dsmall : 64*d ≤ b*c) (esmall : 64*e ≤ b*c)
    (a1 : 64*d*I w₁ d ≤ b*c*I w₂ e) (a2 : 64*c*e*I w₂ e ≤ b*c*I w₁ d)
    (sp : 0 < s) (scale : 8*s*(I w₁ d+c*I w₂ e)*d*e=b*c)
    (sol : ∀ r, 0 ≤ r → Short.RI.Mean w₀ w₁ w₂ b c d e r (f r)) :
    (∀ t, 0 < t → t ≤ s → f 0 < f t) ∧
    4*(I w₁ d+c*I w₂ e) ≤ f s-I (I w₀) 1 ∧
    f 0=I (I w₀) 1+I w₁ d+c*I w₂ e := by
  obtain ⟨a,h,b₀⟩ := balancedSharp hc g xd xe dsmall esmall a1 a2 sp scale sol
  have p : 0 < I w₁ d :=
    (show Short.RI.Segment w₁ d K from ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩).massPositive
  have q : 0 < I w₂ e :=
    (show Short.RI.Segment w₂ e K from ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩).massPositive
  have j := mul_pos g.lengths.2.1 q
  exact ⟨a,by grind,b₀⟩

#print axioms Fixed.floorMean
#print axioms balancedSharp
#print axioms balanced
end Prism.Horizon

