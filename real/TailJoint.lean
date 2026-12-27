import FixedCopies
import TailBalanced

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

variable {w v f:ℝ→ℝ}


/-- A stationary multiset to the right of some positive rate that
performs at least as well as no resetting. Heights in the list are unrestricted. -/
def TailRates (f:ℝ→ℝ) (n:ℕ):=
  ∃s:ℕ→ℝ,StationaryList f n s ∧ ∀i,i<n → ∃r,0<r ∧ r≤s i ∧ f r≤f 0

theorem tailCritical (h:TailRates f n): CriticalRates f n:=by
  obtain ⟨s,p,_⟩:=h
  exact ⟨s,p⟩

theorem tailJoint (g:Medium w v f b c d e K)
    (h:TailRates (physicalMean g complete) n) :
    b*c*(n:ℝ)^4≤10^87*(b*c+K*joint d e) := by
  obtain ⟨bp,cp,_,p,q⟩:=g.lengths
  have kp:=g.bound
  have k:0≤K:=by linarith
  have bc:=mul_nonneg bp cp.le
  have s : 0≤max d e:=p.trans (le_max_left _ _)
  have pos:0≤K*joint d e:=by unfold joint;positivity
  by_cases a : b*c≤64*max d e
  · have t:=mul_le_mul a (fixedLog kp p q) (sq_nonneg _) (show 0≤64*max d e by positivity)
    have v:=mul_le_mul_of_nonneg_left (coarseCritical g le_rfl le_rfl (tailCritical h)) bc
    unfold joint at *
    linarith [mul_le_mul_of_nonneg_left t k]
  by_cases b₀ : d=0 ∨ e=0
  · have t:=fixedLog kp p q
    have v:=coarseCritical g le_rfl le_rfl (tailCritical h)
    have y : (scaleLog K d e)^2=0:=by
      apply le_antisymm _ (sq_nonneg _)
      rcases b₀ with m|m <;> simpa [m] using t
    rw [y] at v
    linarith [mul_le_mul_of_nonneg_left v bc]
  have dp:0<d:=by rcases p.eq_or_lt with e|e;exact False.elim (b₀ (.inl e.symm));exact e
  have ep:0<e:=by rcases q.eq_or_lt with e|e;exact False.elim (b₀ (.inr e.symm));exact e

  by_cases hn:n=0
  · simp only [hn,Nat.cast_zero,zero_pow (by decide:4≠0),mul_zero]
    positivity
  obtain ⟨t,o,a⟩:=h
  obtain ⟨h₀,hp,y₀,low⟩:=a 0 (by omega)
  have sol:=RealRestart.canonical g
  have roots:=fromList g o
  have edge (i:ℕ) (l:i<n) : h₀≤t i:=y₀.trans (o.2.1 _ _ (Nat.zero_le _) l)
  rw [sol.positive h₀ hp,sol.origin] at low
  have x:64*d≤b*c:=by linarith [le_max_left d e]
  have y:64*e≤b*c:=by linarith [le_max_right d e]
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have bound:=Prism.Horizon.smallIdeal complete g dp ep x y roots
    (fun i j=>Prism.Horizon.smallTail complete g dp ep x y i j roots hp edge low)
    (le_max_left d e) (le_max_right d e)
  unfold joint at *
  linarith

#print axioms tailJoint

theorem tailMin (g:Medium w v f b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (h:TailRates (physicalMean g complete) n) :
    (n:ℝ)^4≤10^87*(1+K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))) := by
  obtain ⟨_,cp,_,p,q⟩:=g.lengths
  have k:0≤K:=le_trans zero_le_one g.bound
  rcases le_total ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)) with a|a
  · rw [min_eq_left a]
    linarith [coarseCritical g dl el (tailCritical h),mul_nonneg k (sq_nonneg (scaleLog K L₁ L₂))]
  rw [min_eq_right a]
  have bc:=mul_pos bp cp
  apply (mul_le_mul_iff_left₀ bc).mp
  have v:=tailJoint g h
  have w:=mul_le_mul_of_nonneg_left (jointMono p q dl el) k
  have u:=(div_mul_cancel₀ (joint L₁ L₂) bc.ne')
  rw [mul_assoc (10^87:ℝ),add_mul,one_mul,mul_assoc K,u]
  linarith

theorem tailUpper (g:Medium w v f b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (h:TailRates (physicalMean g complete) n) :
    (n:ℝ)≤10^22*fixedScale K b c L₁ L₂ := by
  obtain ⟨_,cp,_,p,q⟩:=g.lengths
  have k:0≤K:=le_trans zero_le_one g.bound
  have j:0≤joint L₁ L₂ := by
    have a:=p.trans dl
    have u:=q.trans el
    unfold joint
    exact mul_nonneg (mul_nonneg a u) (a.trans (le_max_left _ _))
  let u:=K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))
  have up:0≤u:=mul_nonneg k (le_min (sq_nonneg _) (div_nonneg j (mul_pos bp cp).le))
  have t:=(bridgeFourth (show 0≤u^(1/4:ℝ) by positivity)).1
  rw [←Real.rpow_mul_natCast up,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one] at t
  have l:(n:ℝ)^4≤10^87*(1+u):=tailMin g bp dl el h
  change (n:ℝ)≤10^22*(1+u^(1/4:ℝ))
  apply unquartic (by positivity)
  rw [mul_pow]
  linarith

#print axioms tailUpper


end Junction
end RealRestart
