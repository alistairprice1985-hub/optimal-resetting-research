import FineExact
import FineClip

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Arbor Prism.JunctionLink

theorem cheap (kp:1≤K) (l:0<L₁) (r:0<L₂) (em:ε≤1) :
    ∃ k:ℕ,1≤k ∧ Witness (fun _=>True) K L₁ L₂ (1+ε) k:=by
  have a := le_min (show (0:ℝ)≤1 by norm_num) (le_min l.le r.le)
  have b := min_le_right (1:ℝ) (min L₁ L₂)
  obtain ⟨n,p,_,u⟩:=BarrierLink.lower complete a (min_le_left _ _)
    (b.trans (min_le_left _ _)) (b.trans (min_le_right _ _)) kp le_rfl
  obtain ⟨b,c,w,g,q,j⟩:=simpler u (show 1+ε≤2 by linarith) p
  exact ⟨n,p,b,c,w,w,trivial,trivial,g,q,j⟩

theorem coarse (kp:1≤K) (l:0<L₁) (r:0<L₂) (big:10^41≤Phi K L₁ L₂)
    (ep:0<ε) (em:ε≤1) (h:1-Real.log ε ≤4000*(1+Real.log (Phi K L₁ L₂))) :
    ∃ k:ℕ,1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^13*k ∧
      Witness (fun _=>True) K L₁ L₂ (1+ε) k:=by
  let T:=stock K L₁ L₂
  have p : Phi K L₁ L₂≤2+T:=lengthBound kp l r
  have u : 1≤T:=by linarith
  obtain ⟨a,b,c⟩:=clipped u ep em
  obtain ⟨j,n,_,d,_,e,_,k,i,z,q⟩:=smallBarrier l r kp (ep.trans_le a) b c
  have m:=clipCounts u ep em h (by linarith) p d e
  have g:((j:ℝ)+1)*(n+1)≤8388608*(k:ℝ):=by exact_mod_cast z
  obtain ⟨b,c,w,f,L,M⟩:=simpler q (show 1+ε≤1+clip T ε by linarith) i
  exact ⟨k,i,by linarith [Nat.cast_nonneg (α:=ℝ) k],b,c,w,w,trivial,trivial,f,L,M⟩

theorem lowerBound (kp:1≤K) (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1) :
    ∃ k:ℕ,1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^41*k ∧
      Witness (fun _=>True) K L₁ L₂ (1+ε) k:=by
  by_cases big:10^41≤Phi K L₁ L₂
  · by_cases h:1-Real.log ε ≤4000*(1+Real.log (Phi K L₁ L₂))
    · obtain ⟨k,u,y,q⟩:=coarse kp l r big ep em h
      exact ⟨k,u,by linarith [Nat.cast_nonneg (α:=ℝ) k],q⟩
    obtain ⟨k,u,y,⟨b,c,w,v,_,_,f,a,t⟩,_⟩:=highPrecision kp l r big ep (le_of_not_ge h)
    exact ⟨k,u,by linarith [Nat.cast_nonneg (α:=ℝ) k],b,c,w,v,trivial,trivial,f,a,t⟩
  obtain ⟨k,u,m⟩:=cheap kp l r em
  refine ⟨k,u,?_,m⟩
  have q:(1:ℝ)≤k:=by exact_mod_cast u
  apply (min_le_left _ _).trans
  linarith

theorem many (kp:1≤K) (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1)
    {lengths:ℝ→ℝ→Prop} (full:lengths L₁ L₂) :
    ∃ k:ℕ,1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^41*k ∧
      Possible K lengths (Achieves (1+ε)) k:=by
  obtain ⟨k,i,x,b,c,w,v,_,_,g,_,h⟩:=lowerBound kp l r ep em
  exact ⟨k,i,x,_,_,full,_,_,_,_,_,g,h⟩

#print axioms coarse
#print axioms lowerBound
#print axioms many

end Spacing

end RealRestart
