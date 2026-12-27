import SemigroupSample
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open Filter Topology Short.RI Short.Vol
variable {α β γ φ ψ χ:ℝ→ℝ}

/-- A lower-sum primitive has the ordinary derivative wherever its
    integrand is continuous in the interior. -/
theorem darDerivative (b:0<t) (h:ContinuousAt φ t)
    (w:∀s:ℝ,0<s → Short.Vol.Integral φ s (ψ s-c)) :
    HasDerivAt ψ (φ t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε i
  obtain ⟨δ,k,v⟩:=Metric.continuousAt_iff.mp h (ε/2) (half_pos i)
  have m (x:ℝ) (y:t-δ<x) (z:x<t+δ):φ t-ε/2≤φ x ∧ φ x≤φ t+ε/2:=by
    have r:=v (x:=x) (by rw [Real.dist_eq,abs_lt];grind)
    rw [Real.dist_eq,abs_lt] at r
    grind
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
      (show t-δ<t by grind) (show t<t+δ by grind)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b),self_mem_nhdsWithin] with u g q e
  have z:0<u:=q
  have l:u≠t:=e
  obtain ⟨d,f⟩:=g
  rw [slope_def_field,Real.dist_eq,abs_lt]
  rcases lt_or_gt_of_ne l with a|a
  · have r:=Short.Vol.interval (w u z) (w t b) z.le a.le
      (fun x p h=>m x (d.trans_le p) (by grind))
    rw [show (ψ u-ψ t)/(u-t)=(ψ t-ψ u)/(t-u) by rw [←neg_sub (ψ t),←neg_sub t,neg_div_neg_eq]]
    have j:=sub_pos.mpr a
    have i₀:=mul_pos j i
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ j]
      grind
    rw [sub_lt_iff_lt_add,div_lt_iff₀ j]
    grind
  have r:=Short.Vol.interval (w t b) (w u z) b.le a.le
    (fun x p h=>m x (by grind) (h.trans_lt f))
  have j:=sub_pos.mpr a
  have i₀:=mul_pos j i
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ j]
    grind
  rw [sub_lt_iff_lt_add,div_lt_iff₀ j]
  grind

#print axioms darDerivative

end RealRestart.Transition

