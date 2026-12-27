import FineAttain
import FineMetric

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Prism.JunctionLink Arbor Boundary

def Witness (P:(ℝ→ℝ)→Prop) (K d e t:ℝ) (n:ℕ) :=
  ∃ b c:ℝ, ∃ w v:ℝ→ℝ,P w ∧ P v ∧ ∃ g:Medium (fun _=>1) w v b c d e K,
    Robust.Selected n t (physicalMean g complete) ∧ Achieves t (physicalMean g complete) n

theorem realizeMode {P:(ℝ→ℝ)→Prop} {b c y:ℝ}
    {mode:Design ℝ} (w:∀v,mode.accepts v → P v)
    (q:Visible mode complete b c L₁ L₂ K n y) (i:1≤n) (v:x≤y) :
    Witness P K L₁ L₂ x n := by
  obtain ⟨w₁,w₂,p₁,p₂,g,s⟩:=q
  have a:=relax (Prism.JunctionLink.canonical complete g) s v
  exact ⟨b,c,w₁,w₂,w w₁ p₁,w w₂ p₂,g,a,achieves a i⟩

theorem highPrecision (kp:1≤K) (l:0<L₁) (r:0<L₂) (big:10^41≤Phi K L₁ L₂)
    (ep:0<ε) (h:4000*(1+Real.log (Phi K L₁ L₂))≤1-Real.log ε) :
    ∃ k:ℕ,1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^29*k ∧
      Witness UnitNearVertex K L₁ L₂ (1+ε) k ∧
      ∀N:ℕ,Witness (JetNearVertex N) K L₁ L₂ (1+ε) k := by
  obtain ⟨b,m,_,xn,nx,q,j⟩:=resources kp l r big
  obtain ⟨k,p,i,u,a,f,v⟩:=layout q nx xn ep h
  have d:=j k (scale p) (node (shrink p)) f v
  have y:1+ε≤1+scale p^13:=by linarith
  refine ⟨k,i,u,realizeMode (fun _=>nearVertex) (d smoothForm) i y,?_⟩
  intro N
  exact realizeMode (fun _ z=>(jetAtVertex z).1) (d (jets ℝ (N+1))) i y
#print axioms highPrecision

end Spacing

end RealRestart
