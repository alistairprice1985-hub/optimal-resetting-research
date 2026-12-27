import TailWinners
noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

variable {lengths:ℝ→ℝ→Prop}

theorem tailPeak (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (full:lengths L₁ L₂) (caps:∀d e,lengths d e → d≤L₁ ∧ e≤L₂):
    ∃m n:ℕ,Largest (ClassAt K b c lengths Winners) m ∧
      Largest (ClassAt K b c lengths TailRates) n ∧ m≤n ∧
      (b*c)^3*psi K L₁ L₂≤10^54*(1+(m:ℝ)) ∧
      (b*c)^(1/4:ℝ)*(n:ℝ)≤10^22*psi K L₁ L₂ ∧
      (1≤2*c → min L₁ L₂≤b →
        front K b L₁ L₂≤10^212*(1+(m:ℝ))^4 ∧
        (n:ℝ)^4≤10^88*(1+front K b L₁ L₂)):=by

  have lower : ClassAt K b c lengths Winners 0:=by
    obtain ⟨w,u,_,_,g,_⟩:=fixedOne kp bp cp unit l r
    exact ⟨_,_,full,_,_,_,g,[],rfl,by simp,by simp⟩
  have upper (n:ℕ) (a:ClassAt K b c lengths TailRates n):
      (n:ℝ)≤10^22*fixedScale K b c L₁ L₂:=by
    obtain ⟨d,e,p,_,_,_,g,q⟩:=a
    exact tailUpper g bp (caps _ _ p).1 (caps _ _ p).2 q
  have sub (n:ℕ) (a:ClassAt K b c lengths Winners n):ClassAt K b c lengths TailRates n:=by
    obtain ⟨d,e,p,_,_,_,g,q⟩:=a
    exact ⟨d,e,p,_,_,_,g,toTail q⟩
  obtain ⟨m,M,_⟩:=peak ⟨_,lower⟩ (fun n a=>upper _ (sub n a))
  obtain ⟨n,N,p⟩:=peak ⟨_,sub _ lower⟩ upper
  refine ⟨m,n,M,N,N.2 _ (sub _ M.1),?_,?_,?_⟩
  · by_cases h:10^54<(b*c)^3*psi K L₁ L₂
    · obtain ⟨k,i,j,o⟩:=fixedMenus kp bp cp unit l r h
      have a:(k:ℝ)≤m:=Nat.cast_le.mpr (M.2 k (menuWins full i o))
      linarith
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  · have w:=psiCompare kp bp cp unit l r
    have e:=mul_le_mul_of_nonneg_left p (show 0≤(b*c)^(1/4:ℝ) by positivity)
    rw [mul_left_comm] at e
    exact e.trans (mul_le_mul_of_nonneg_left w.2 (by positivity))
  intro half sm
  constructor
  · by_cases h:10^212<front K b L₁ L₂
    · obtain ⟨k,i,j,_,o⟩:=frontOffer kp bp cp unit l r sm
      have q:0≤front K b L₁ L₂:=by linarith
      have pay:=mul_le_mul_of_nonneg_right (show 1≤4*c^2 by nlinarith) q
      rcases o with rfl | o
      · norm_num at j;linarith
      have a:(k:ℝ)≤m:=Nat.cast_le.mpr (M.2 k (menuWins full i o))
      have w:=pow_le_pow_left₀ (by positivity) (a.trans (show (m:ℝ)≤1+m by linarith)) 4
      linarith [pow_nonneg (show 0≤(k:ℝ) by positivity) 4]
    have t:1≤(1+(m:ℝ))^4:=one_le_pow₀ (by simp)
    linarith
  obtain ⟨d,e,p,_,_,_,g,q⟩:=N.1
  exact frontLimit kp bp half l r (tailMin g bp (caps _ _ p).1 (caps _ _ p).2 q)

#print axioms tailPeak
end Junction
end RealRestart
