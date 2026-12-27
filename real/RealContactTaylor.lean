import PhysicalTable
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace RealRestart.Contacts
open Optical.Taper Prism.JunctionLink Arbor Set Filter Topology
open scoped ContDiff
variable {K b c L₁ L₂ r t B x y z a d : ℝ} {f w v w₀ : ℝ→ℝ}
variable {j k n m:ℕ} {s:List ℝ}
set_option maxHeartbeats 1400000

def Regular (f:ℝ→ℝ):Prop:=
  ∀n:ℕ,ContDiffOn ℝ n f (Ioi 0)

theorem smooth (h:∀j:ℕ,DifferentiableOn ℝ (iteratedDeriv j f) (Ioi 0)) : Regular f := by
  intro n
  induction n generalizing f with
  | zero =>
    have j:=(h 0).continuousOn
    simpa [contDiffOn_zero] using j
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨by simpa using h 0,?_,ih ?_⟩
    · intro e
      simp at e
    intro j
    rw [←iteratedDeriv_succ']
    exact h _

theorem regularMean (g:Medium w v w₀ b c L₁ L₂ K) : Regular (physicalMean g complete) := by
  apply smooth
  intro j r p
  have d:=ordinary ((g.solved complete).2 (j+1) j (by omega)) (mem_Ioi.mp p)
  have h:=liftDerivative (meanDerivatives g j) (mem_Ioi.mp p)
    (d.const_mul ((-1:ℝ)^j*(j.factorial:ℝ)))
  exact h.differentiableAt.differentiableWithinAt

theorem truncate (p:0<x) (van:∀i:ℕ,0 < i → i ≤ n → iteratedDeriv i f x=0) (r:ℝ):
    taylorWithinEval f n (Ioi 0) x r=f x:=by
  induction n with
  | zero => exact taylor_within_zero_eval f _ _ _
  | succ n ih =>
    rw [taylorWithinEval_succ,ih (fun i a b=>van i a (by omega)),
      iteratedDerivWithin_of_isOpen isOpen_Ioi (mem_Ioi.mpr p),van _ (by omega) le_rfl]
    simp

theorem coefficient (u:Regular f) (p:0<x)
    (van:∀i:ℕ,0 < i → i ≤ n → iteratedDeriv i f x=0):
    Tendsto (fun r:ℝ => (f r-f x)/(r-x)^(n+1)) (𝓝[>] x)
      (𝓝 ((((n:ℝ)+1)*(n.factorial:ℝ))⁻¹ * iteratedDeriv (n+1) f x)) := by
  have h:=Real.taylor_tendsto (convex_Ioi (0:ℝ)) (mem_Ioi.mpr p) (u (n+1))
  have l : 𝓝[>] x ≤ 𝓝[Ioi (0:ℝ)] x := nhdsWithin_mono _ (Ioi_subset_Ioi p.le)
  let A:=(((n:ℝ)+1)*(n.factorial:ℝ))⁻¹ * iteratedDeriv (n+1) f x
  have y := (h.mono_left l).add (tendsto_const_nhds (x:=A))
  rw [zero_add] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have q : r-x≠0:=(sub_pos.mpr (mem_Ioi.mp hr)).ne'
  dsimp only [A]
  rw [taylorWithinEval_succ,truncate p van,
    iteratedDerivWithin_of_isOpen isOpen_Ioi (mem_Ioi.mpr p),smul_eq_mul]
  field_simp
  ring

#print axioms regularMean
#print axioms coefficient

end RealRestart.Contacts
