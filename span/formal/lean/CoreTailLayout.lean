import CoreTail
import CoreIntegralLaw

/-! Transport the law on distinct real sites to the indexed layouts
used in the integral obstruction. -/
noncomputable section
open Finset Real ResetSpanCheck ResetSpanCheck.CoreTail
namespace BrownianSpan.Layout

variable {n : ℕ} (d : Layout n) {a B ν k : ℝ}

def tailSites : Finset ℝ := univ.image d.x

def weights : ℝ → ℝ := Function.extend d.x d.p (fun _ => 0)

theorem weights_eq (i : Fin n) : d.weights (d.x i) = d.p i :=
  d.inj.extend_apply _ _ _

theorem sum_tailSites (g : ℝ → ℝ) :
    ∑ t ∈ d.tailSites, g t = ∑ i, g (d.x i) := sum_image d.inj.injOn

theorem atSites {Q : ℝ → Prop} (h : ∀ i, Q (d.x i)) :
    ∀ t ∈ d.tailSites, Q t := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact h i

theorem asLaw : Law d.tailSites d.weights := by
  constructor
  · exact d.atSites (Q:=fun y => 0 < y) d.pos
  · apply d.atSites (Q:=fun y => 0 < d.weights y)
    intro i
    rw [d.weights_eq]
    exact d.prob i
  · rw [d.sum_tailSites]
    simpa only [d.weights_eq] using d.total

theorem asTransform : F d.tailSites d.weights = d.transform := by
  funext q
  unfold F lap transform
  rw [d.sum_tailSites]
  apply sum_congr rfl
  intro i _
  simp only [d.weights_eq,id]
  rw [show -d.x i*q = -q*d.x i by ring]

theorem asMean : mean d.tailSites d.weights = d.meanSite := by
  unfold mean meanSite
  rw [d.sum_tailSites]
  simp only [d.weights_eq]

theorem asMass (t : ℝ) : cdf d.tailSites d.weights t = d.massAtMost t := by
  unfold cdf massAtMost
  rw [d.sum_tailSites]
  simp only [d.weights_eq,mul_ite,mul_one,mul_zero]

/-- Either the small-span comparison or one of the three scale rows suffices
for the CDF hypothesis used in the integral obstruction. -/
theorem tailCDF (ap : 0 < a) (top : ∀ i, d.x i ≤ B)
    (bounds : 10*B ≤ 37*a ∨ ∃ ν k : ℝ, 0 < ν ∧
      (∀ q : ℝ, 0 < q → (ν^2+q^2)*d.transform q ≤ ν^2) ∧
      exp 1 * ν / 2 ≤ k ∧ Rows (k*B) (k*a)) :
    ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2) := by
  have h : CDF d.tailSites d.weights a := by
    apply eitherCDF d.asLaw ap (B:=B) (d.atSites (Q:=fun y => y ≤ B) top)
    rcases bounds with h | ⟨ν,k,np,op,sc,rows⟩
    · exact .inl h
    · refine .inr ⟨ν,k,np,?_,sc,rows⟩
      rw [d.asTransform]
      exact fun q hq => sub_nonpos.mpr (op q hq)
  intro t ht
  simpa only [d.asMass,d.asMean] using h t ht

#print axioms tailCDF
end BrownianSpan.Layout
