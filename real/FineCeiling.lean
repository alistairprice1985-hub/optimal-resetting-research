import FineGeometry
import FinePrice
import FineLower
import Mathlib.Data.List.FinRange

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Prism.Precision Arbor
variable {E d e D b c:ℝ}

variable {w v z:ℝ→ℝ} {f:ℝ→ℝ}

theorem satisfies (a:Achieves x f n) : GlobalRates f n := by
  obtain ⟨M,l,m,o⟩:=a
  let t:=fun i:Fin n=>l i.val
  have r:StrictMono t:=by
    intro i j h
    exact o.ordered (show i.val<j.val from h) j.isLt
  refine ⟨List.ofFn t,by simp,List.nodup_ofFn.mpr r.injective,?_⟩
  intro y h
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  have p:=o.contacts i.val i.isLt
  apply globalIff.mp
  refine ⟨p.1,?_⟩
  intro x q
  dsimp [t]
  rw [p.2]
  exact m _ q

theorem ceiling (l:0<L₁) (r:0<L₂)
    (g:Medium w v z b c d e K) (dl:d≤L₁) (el:e≤L₂)
    (ep:0<ε) (em:ε≤1) (u:Achieves (1+ε) (Prism.JunctionLink.physicalMean g complete) n) :
    (n:ℝ)≤10^28*law (Phi K L₁ L₂) (1-Real.log ε):=by
  have h:=countAt g dl el (Or.inl (localOfGlobal (satisfies u)))
  obtain ⟨_,_,_,y⟩:=ceilingPhi g.bound l.le r.le
  have t:0≤Phi K L₁ L₂:=by linarith
  unfold law
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤10^28)]
  refine le_min (by linarith) ?_
  obtain ⟨_,_,_,dp,eq⟩:=g.lengths
  obtain ⟨D,i,s,j⟩:=geometry g.bound l r dp eq dl el
  obtain ⟨a,p,k,q,h,size,c⟩:=choices g.bound y s i ep em rfl
  obtain ⟨M,f,pl,valid⟩:=u
  exact (Prism.Precision.upper complete g (j a q) size ep em h
    (RealRestart.canonical g) valid pl).trans c
#print axioms satisfies
#print axioms ceiling

end Spacing

end RealRestart
