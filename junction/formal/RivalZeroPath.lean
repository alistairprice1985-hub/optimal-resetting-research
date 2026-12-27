import FixedBase
import JunctionLinkZero
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism.JunctionLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r t s u v A B K D L M X Y α β : R}
variable {F G f g ρ w w₀ w₁ w₂ : R → R}

open Short
namespace RivalZero

theorem unitPath (hc : CompleteUnit R) : I (I (fun _ : R=> (1:R))) 1≤1 := by
  have p := Pr.primitive (regularC (L:=(1:R)) 1) hc
  have q := Pr.primitive (p.reg hc) hc
  have y := up q hc (le_refl _) zero_le_one (le_refl _) (a:=1) (by
    intro x a b
    have v := up p hc (le_refl _) a b (a:=1) (fun _ _ _=>le_refl _)
    have := p.ok.zero hc zero_le_one
    grind)
  have := q.ok.zero hc zero_le_one
  grind

/-- Lower envelope at the specified solvers, so that any extra lower
    estimates on these two actual responses can be used directly. -/
theorem floor (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    {s₁ : Short.RI.Segment w₁ d K} {s₂ : Short.RI.Segment w₂ e K}
    (p : Solver s₁) (q : Solver s₂) (hr : 0<r) :
    I (I w₀) 1+p.model.rho r+c*q.model.rho r+
      r*(b*c)*p.model.rho r*q.model.rho r≤physicalMean g hc r := by
  obtain ⟨hb,hl,hunit,_,_⟩ := g.lengths
  obtain ⟨C,S,A,B,P,T,V,W,h,j⟩ := regPath hc g.floor.1 hb hl hunit
  have nn := le_of_lt hr
  have hx : 0 < (p.model.X r).v := p.rhoPositive nn
  have hy : 0 < (q.model.X r).v := q.rhoPositive nn
  have eq := ((canonical hc g).spatial r nn _).mp (Short.RI.solution p q hc hb hl hunit h j nn)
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
  change I (I w₀) 1+(p.model.X r).v+c*(q.model.X r).v+
    r*(b*c)*(p.model.X r).v*(q.model.X r).v≤_
  rw [←eq]
  simp only [val,profile,YLow.mean,YLow.interval,junction,YLow.add,times,rate]
  grind

#print axioms unitPath
#print axioms floor
end RivalZero
end Prism.JunctionLink
