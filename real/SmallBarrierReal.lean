import RelativeReal
import BarrierBracket

namespace RealRestart
open BarrierLink

/-- At prescribed positive arm lengths d,e, write L=min(1,d,e).
    With T=K L², relative barrier ε and T ε¹⁰ ≥ 1, the size and precision
    indices j,n give matching bounds up to absolute factors. -/
theorem smallBarrier {d e K ε : ℝ} (pd : 0<d) (pe : 0<e) (kp : 1≤K)
    (p : 0<ε) (u : ε≤1) (band : 1≤K*(min 1 (min d e))^2*ε^10) :
    ∃ j n:ℕ, (2:ℝ)^j≤K*(min 1 (min d e))^2 ∧ K*(min 1 (min d e))^2≤2^(j+1) ∧
      ε*(2:ℝ)^n≤1 ∧ 1≤ε*2^(n+1) ∧
      UpperCount complete d e K (1+ε) (502*((j+1)*(n+1))) ∧
      ∃ k:ℕ,1≤k ∧ (j+1)*(n+1)≤8388608*k ∧ Realizes complete d e K (1+ε) k := by
  have sel : min 1 (min d e)=1 ∨ min 1 (min d e)=d ∨ min 1 (min d e)=e:=by
    rcases min_choice (1:ℝ) (min d e) with a|a
    · exact Or.inl a
    rw [a];exact Or.inr (min_choice d e)
  exact BarrierLink.full complete pd pe sel
    (le_min zero_le_one (le_min (le_of_lt pd) (le_of_lt pe))) (min_le_left _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _)) kp p u band

#print axioms smallBarrier
end RealRestart

