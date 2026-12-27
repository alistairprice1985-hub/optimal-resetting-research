import FixedLocalLong
import FixedLocalPrice
import FixedBudget
import FixedChoice

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}

theorem attainLocal (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    ∃ n:ℕ,StrictFixed b c K L₁ L₂ n ∧
      (b*c)^3*Phi K L₁ L₂≤10^54*(1+(n:ℝ)):=by
  have none:=emptyLocal kp bp cp unit l r
  rcases le_total (min L₁ L₂) 1 with h|h
  · rcases le_or_gt (K*(b*c)^2*(min L₁ L₂)^2) (10^210) with cheap|big
    · exact ⟨0,none,phiBudget kp bp cp unit l r (by
        simp only [Nat.cast_zero,add_zero,one_pow,mul_one];exact cheap)⟩
    obtain ⟨n,_,q,w⟩:=shortWells kp bp cp unit l r h big
    obtain ⟨v,u,p,x,g,a,qs,t,z,A,j,_⟩:=w
    refine ⟨n,⟨v,u,p,x,g,a,qs,t,z,A,j,False.elim⟩,phiBudget kp bp cp unit l r ?_⟩
    have e:=pow_le_pow_left₀ (show 0≤(n:ℝ) by positivity) (show (n:ℝ)≤1+n by linarith) 4
    linarith [show 0≤(n:ℝ)^4 by positivity]
  have c₀:=(longPhi kp l r h).trans (psiCompare kp bp cp unit l r).1
  have v:=mul_le_mul_of_nonneg_left c₀ (show 0≤(b*c)^3 by positivity)
  rcases offer kp bp cp unit l r with small|⟨n,i,f,full⟩
  · have w:=scoreBound kp bp cp unit l r (m:=1) le_rfl (by simpa using small)
    exact ⟨0,none,v.trans (by simpa using w)⟩
  exact ⟨n,strictGlobal full,v.trans ((scoreBound kp bp cp unit l r i f).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))⟩

#print axioms attainLocal

end Junction
end RealRestart
