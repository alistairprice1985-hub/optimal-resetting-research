import FineDyadic
import PreciseCount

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

theorem priced (a:1≤E)
    (c:(p:ℝ)+1≤4*E) (w:(j:ℝ)+1≤10*(1+window x E))
    (t:(i:ℝ)≤150*(E*(1+window x E))) :
    price ℝ i p j ≤10^28*(E*(1+window x E)):=by
  have r:=windowNN x E
  have e:0<E:=by linarith
  have u:=mul_le_mul w c (by positivity) (by positivity)
  have v:0<E*(1+window x E):=by positivity
  unfold price
  linarith

theorem priceIndex (kp:1≤K) (a:1≤x) (v:K*D^2≤64*x^4) (h:1≤E) :
    ∃i:ℕ,(1≤D → K≤2^i) ∧ (i:ℝ)≤150*(E*(1+window x E)):=by
  by_cases d:1≤D
  · have b:=pow_le_pow_left₀ zero_le_one d 2
    rw [one_pow] at b
    have y:=mul_le_mul_of_nonneg_left b (show 0≤K by linarith)
    obtain ⟨i,t,u⟩:=longIndex kp a (by linarith) h
    exact ⟨i,fun _=>t,u⟩
  have z:=windowNN x E
  have e:0<E:=by linarith
  exact ⟨0,fun w=>False.elim (d w),by norm_num;positivity⟩

theorem choices (kp:1≤K) (a:1≤x) (v:K*D^2≤64*x^4) (dp:0≤D)
    (ep:0<ε) (em:ε≤1) (e:E=1-Real.log ε) :
    ∃i p j:ℕ,(1≤D → K≤2^i) ∧ 1≤(2:ℝ)^p*ε ∧
      Size K D p j ∧ price ℝ i p j ≤10^28*(E*(1+window x E)):=by
  have h:1≤E:=by linarith [Real.log_nonpos ep.le em]
  obtain ⟨i,z,u⟩:=priceIndex kp a v h
  obtain ⟨p,b,q,c⟩:=binary e ep em
  obtain ⟨j,t,w,r⟩:=wideIndex h (by linarith : 0<x) q
  refine ⟨i,p,j,z,b,⟨dp,t,?_⟩,priced h c w u⟩
  have z:=pow_le_pow_left₀ (by positivity) r 2
  linarith [show 0≤x^4 by positivity]
#print axioms choices

end Spacing

end RealRestart
