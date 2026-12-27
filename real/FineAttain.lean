import FineResource
import SmallBarrierReal

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Prism.JunctionLink Arbor
variable {b c d e t q:ℝ} {f:ℝ→ℝ} {w v z:ℝ→ℝ}

/-- Equality is allowed at the separating point. A list may include zero. -/
def Achieves (q:ℝ) (f:ℝ→ℝ) (n:ℕ) :=
  ∃M:ℝ, ∃s:ℕ→ℝ, (∀r,0≤r → M≤f r) ∧ BarrierCap.Listed f M q n s

theorem achieves (a:Robust.Selected n q f) (i:1≤n) : Achieves q f n := by
  obtain ⟨s,r,z⟩:=a
  have h:=r 0 i
  have eq (j:ℕ) (l:j<n) : f (s j)=f (s 0) :=
    le_antisymm ((r j l).2 _ h.1) (h.2 _ (r j l).1)
  refine ⟨f (s 0),s,h.2,fun _ p=>h.2 _ p.le,fun j l=>⟨(r j l).1,eq j l⟩,?_⟩
  intro j y
  obtain ⟨_,x,l,b,u⟩:=z j (j+1) (Nat.lt_succ_self _) y
  rw [eq j (by omega)] at u
  exact ⟨x,l,b,u.le⟩

theorem relax {g:Medium w v z b c d e K} (p:Result g complete f)
    (a:Robust.Selected n t f) (wq:q≤t) : Robust.Selected n q f := by
  obtain ⟨s,h,r⟩:=a
  refine ⟨s,h,?_⟩
  intro i j x y
  obtain ⟨a,z,l,b,u⟩:=r _ _ x y
  have i₀:=(h i (x.trans y)).1
  have m:=p.grows _ i₀
  exact ⟨a,z,l,b,lt_of_le_of_lt (mul_le_mul_of_nonneg_right wq (by linarith)) u⟩

theorem simpler (m:BarrierLink.Realizes complete d e K t n) (u:q≤t) (i:1≤n) :
    ∃ b c w, ∃ g:Medium (fun _=>1) w w b c d e K, Robust.Selected n q (physicalMean g complete) ∧
      Achieves q (physicalMean g complete) n := by
  obtain ⟨b,c,w,g,f,p,a,_⟩:=m
  have s:=relax p a u
  have h:=Prism.JunctionLink.canonical complete g
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have j:=carry s (fun r v=>(h.spatial _ v _).mp ((p.spatial _ v _).mpr rfl))
  exact ⟨b,c,w,g,j,achieves j i⟩
#print axioms simpler

end Spacing

end RealRestart
