import FixedChoice
import FixedBudget
import FixedPsi

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- The same scale applies to every intermediate class between smooth
densities with prescribed full lengths and arbitrary admissible densities
under two length caps. The junction coordinate b stays fixed. -/
def CountLaw (b c K L₁ L₂:ℝ) (P:ℕ→Prop) :=
  ∃ n:ℕ,Largest P n ∧ 1≤n ∧
    (b*c)^3*psi K L₁ L₂≤10^54*(n:ℝ) ∧
    (b*c)^(1/4:ℝ)*(n:ℝ)≤10^22*psi K L₁ L₂

theorem fixedOrder (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    {P:ℕ→Prop} (lower:∀n,SmoothFixed b c K L₁ L₂ n → P n)
    (upper:∀n,P n → PossibleFixed b c K L₁ L₂ n) :
    CountLaw b c K L₁ L₂ P:=by
  obtain ⟨m,i,j,a,_⟩:=enough kp bp cp unit l r (offer kp bp cp unit l r)
  have ub (n:ℕ) (h:P n) : (n:ℝ)≤10^22*fixedScale K b c L₁ L₂:=by
    obtain ⟨d,e,p,q,_,_,_,g,v⟩:=upper n h
    exact fixedUpper g bp p q v
  obtain ⟨n,best,u⟩:=peak ⟨m,lower m a⟩ ub
  have t:=best.2 m (lower m a)
  have w:=psiCompare kp bp cp unit l r
  refine ⟨n,best,i.trans t,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left w.1 (show 0≤(b*c)^3 by positivity)).trans
    exact j.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) (by positivity))
  have e:=mul_le_mul_of_nonneg_left u (show 0≤(b*c)^(1/4:ℝ) by positivity)
  rw [mul_left_comm] at e
  exact e.trans (mul_le_mul_of_nonneg_left w.2 (by positivity))

theorem fixedMenus (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (big:10^54<(b*c)^3*psi K L₁ L₂) :
    ∃ m:ℕ, 1≤m ∧ (b*c)^3*psi K L₁ L₂≤10^54*(m:ℝ) ∧ Menu b c K L₁ L₂ m:=by
  obtain ⟨m,i,j,_,h⟩:=enough kp bp cp unit l r (offer kp bp cp unit l r)
  have t:=(mul_le_mul_of_nonneg_left (psiCompare kp bp cp unit l r).1
    (show 0≤(b*c)^3 by positivity)).trans j
  refine ⟨m,i,t,menu ?_⟩
  rcases h with rfl|h
  · simp only [Nat.cast_one,mul_one] at t
    exact False.elim (not_le.mpr big t)
  exact h

#print axioms fixedOrder
#print axioms fixedMenus

end Junction
end RealRestart
