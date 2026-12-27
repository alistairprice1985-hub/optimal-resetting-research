import SemigroupPlane
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open Filter Topology Short.RI Short.Vol
variable {α β γ φ ψ χ:ℝ→ℝ}

open Arbor
variable {F J H:Arbor.Tree ℝ} {l:Lengths c b d e}

variable {P:ℝ×ℝ→ℝ} {w:ℝ×ℝ} {z:ℝ}

theorem littleSquare [HasContDiffBump ℝ] (y:ℝ×ℝ) (i:0<ε) :
    ∃P:ℝ×ℝ→ℝ,ContDiff ℝ 2 P ∧ (∀x,0≤P x) ∧
      (P =ᶠ[𝓝 y] fun _=>1) ∧ ∀ x,ε<dist x y → P =ᶠ[𝓝 x] fun _=>0 := by
  let f:ContDiffBump y.1:=⟨ε/2,ε,half_pos i,half_lt_self i⟩
  let g:ContDiffBump y.2:=⟨ε/2,ε,half_pos i,half_lt_self i⟩
  let P (x:ℝ×ℝ):=f x.1*g x.2
  have h:ContDiff ℝ 2 f:=f.contDiff (n:=2)
  have k:ContDiff ℝ 2 g:=g.contDiff (n:=2)
  refine ⟨P,(h.comp contDiff_fst).mul (k.comp contDiff_snd),fun _=>mul_nonneg f.nonneg g.nonneg,?_,?_⟩
  · filter_upwards [f.eventuallyEq_one.comp_tendsto (continuous_fst.tendsto y),
      g.eventuallyEq_one.comp_tendsto (continuous_snd.tendsto y)] with z p q
    change f z.1=1 at p
    change g z.2=1 at q
    change f z.1*g z.2=1
    rw [p,q,one_mul]
  intro x q
  have t:Continuous (fun u=>dist u y):=continuous_id.dist continuous_const
  filter_upwards [(t.tendsto x).eventually (lt_mem_nhds q)] with u p
  change ε<dist u y at p
  rw [Prod.dist_eq,lt_max_iff] at p
  rcases p with a|a
  · exact (congrArg (·*g u.2) (f.zero_of_le_dist a.le)).trans (zero_mul _)
  exact (congrArg (f u.1*·) (g.zero_of_le_dist a.le)).trans (mul_zero _)

theorem planeBump [HasContDiffBump ℝ] (x y:ℝ×ℝ) (h:x≠y) (c b d e:ℝ) :
    ∃P:ℝ×ℝ→ℝ,FlatGraph c b d e (restrictEdges c b P) ∧ (∀x,0≤P x) ∧
      (P =ᶠ[𝓝 y] fun _=>1) ∧ (P =ᶠ[𝓝 x] fun _=>0) ∧
      (∀z∈corners c b d e,z≠y → P z=0) := by
  let S:=insert x (corners c b d e) \ {y}
  have k:S.Finite:=((cornersFinite _ _ _ _).insert x).diff
  have u:y∈Sᶜ:=fun w=>w.2 rfl
  obtain ⟨δ,t,m⟩:=Metric.mem_nhds_iff.mp (k.isClosed.isOpen_compl.mem_nhds u)
  obtain ⟨P,s,n,v,z⟩:=littleSquare y (half_pos t)
  have a (p:ℝ×ℝ) (w:p∈insert x (corners c b d e)) (q:p≠y) : P =ᶠ[𝓝 p] fun _=>0:=by
    apply z
    apply (half_lt_self t).trans_le
    exact le_of_not_gt (fun r=>m (Metric.mem_ball.mpr r) ⟨w,q⟩)
  refine ⟨P,planeFlat s ?_,n,v,a _ (Set.mem_insert _ _) h,
    fun p g r=>(a _ (Set.mem_insert_of_mem _ g) r).eq_of_nhds⟩
  intro p g
  by_cases r:p=y
  · rw [r]
    exact ⟨1,v⟩
  exact ⟨0,a _ (Set.mem_insert_of_mem _ g) r⟩

#print axioms planeBump

end RealRestart.Transition

