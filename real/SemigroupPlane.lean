import SemigroupFlatTest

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

def restrictEdges (c b:ℝ) (P:ℝ×ℝ→ℝ) : Arbor.Tree ℝ :=
  ⟨fun x=>P (x,0),fun x=>P (c+x,0),fun x=>P (c+b+x,0),fun x=>P (c,x)⟩

def corners (c b d e:ℝ) : Set (ℝ×ℝ) := {(0,0),(c,0),(c+b,0),(c+b+d,0),(c,e)}

theorem cornersFinite (c b d e:ℝ) : (corners c b d e).Finite := by
  unfold corners
  exact ((((Set.finite_singleton _).insert _).insert _).insert _).insert _

theorem flatLine {g:ℝ→ℝ×ℝ} (h:ContDiff ℝ 2 P) (k:ContDiff ℝ 2 g)
    (i:g 0∈corners c b d e) (j:g L∈corners c b d e)
    (p:∀w∈corners c b d e,∃u,P =ᶠ[𝓝 w] fun _=>u) : FlatTest L (P ∘ g) := by
  obtain ⟨_,u⟩:=p _ i
  obtain ⟨_,v⟩:=p _ j
  exact ⟨h.comp k,⟨_,u.comp_tendsto (k.continuous.tendsto _)⟩,
    ⟨_,v.comp_tendsto (k.continuous.tendsto _)⟩⟩

theorem planeFlat (h:ContDiff ℝ 2 P) (p:∀w∈corners c b d e,∃u,P =ᶠ[𝓝 w] fun _=>u) :
    FlatGraph c b d e (restrictEdges c b P) := by
  refine ⟨flatLine (g:=fun x:ℝ=>(x,0)) h (contDiff_id.prodMk contDiff_const)
    (by simp [corners]) (by simp [corners]) p,
    flatLine (g:=fun x:ℝ=>(c+x,0)) h ((contDiff_const.add contDiff_id).prodMk contDiff_const)
      (by simp [corners]) (by simp [corners]) p,
    flatLine (g:=fun x:ℝ=>(c+b+x,0)) h ((contDiff_const.add contDiff_id).prodMk contDiff_const)
      (by simp [corners]) (by simp [corners]) p,
    flatLine (g:=fun x:ℝ=>(c,x)) h (contDiff_const.prodMk contDiff_id)
      (by simp [corners]) (by simp [corners]) p,?_⟩
  simp [restrictEdges]

theorem planeAt (P:ℝ×ℝ→ℝ) (o:Spot c b d e) : o.get (restrictEdges c b P)=P (coords o) := by
  cases o <;>rfl

theorem planeCostAt (o:Spot c b d e) (p:P =ᶠ[𝓝 (coords o)] fun _=>z) :
    o.get (secondCost (restrictEdges c b P))=0 := by
  have y {g:ℝ→ℝ×ℝ} {x:ℝ} (k:Continuous g)
      (i:P =ᶠ[𝓝 (g x)] fun _=>z): |deriv (deriv (P ∘ g)) x|=0:=by
    rw [(flatDeriv (i.comp_tendsto (k.tendsto _))).2,abs_zero]
  cases o with
  | trunk x _ => exact y (g:=fun a:ℝ=>(a,0)) (x:=x) (continuous_id.prodMk continuous_const) p
  | bridge x _ => exact y (g:=fun a:ℝ=>(c+a,0)) (x:=x) ((continuous_const.add continuous_id).prodMk continuous_const) p
  | back x _ => exact y (g:=fun a:ℝ=>(c+b+a,0)) (x:=x) ((continuous_const.add continuous_id).prodMk continuous_const) p
  | side x _ => exact y (g:=fun a:ℝ=>(c,a)) (x:=x) (continuous_const.prodMk continuous_id) p

#print axioms planeFlat
#print axioms planeCostAt

end RealRestart.Transition

