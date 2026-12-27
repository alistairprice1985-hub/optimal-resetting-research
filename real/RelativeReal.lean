import StoppedReal
import BarrierLink

namespace RealRestart
open BarrierLink

variable {L d e K q ε : ℝ} {j k : ℕ}

theorem relative (pd : 0<d) (pe : 0<e) (kp : 1≤K) (qt : 2≤q)
    (budget : K*(min 1 (min d e))^2≤q^k) :
    UpperCount complete d e K q (k+24) ∧
    ∃ n:ℕ,1≤n ∧ 1+K*(min 1 (min d e))^2≤q^(55*n) ∧ Realizes complete d e K q n := by
  have sel : min 1 (min d e)=1 ∨ min 1 (min d e)=d ∨ min 1 (min d e)=e:=by
    rcases min_choice (1:ℝ) (min d e) with a|a
    · exact Or.inl a
    rw [a];exact Or.inr (min_choice d e)
  exact ⟨BarrierLink.upper complete pd pe sel qt budget,
    BarrierLink.lower complete (le_min zero_le_one (le_min (le_of_lt pd) (le_of_lt pe)))
      (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)) kp qt⟩

theorem relativeSmall (pd : 0<d) (pe : 0<e) (sel : L=1 ∨ L=d ∨ L=e)
    (ep : 0<ε) (u : ε≤1) (left : 1≤2^k*ε) (right : K*L^2≤2^j*ε) :
    UpperCount complete d e K (1+ε) (2+4*(j+22)*(k+4)) :=
  BarrierLink.fine complete pd pe sel ep u left right

#print axioms relative
#print axioms relativeSmall
end RealRestart

