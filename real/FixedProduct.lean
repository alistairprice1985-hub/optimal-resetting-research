import FixedLog

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor
variable {w v z : ℝ→ℝ} {b c d e : ℝ} {n:ℕ}

theorem jointMono (p:0≤d) (q:0≤e) (dl:d≤L₁) (el:e≤L₂) :
    joint d e≤joint L₁ L₂ := by
  unfold joint
  exact mul_le_mul (mul_le_mul dl el q (p.trans dl)) (max_le_max dl el)
    (p.trans (le_max_left _ _)) (mul_nonneg (p.trans dl) (q.trans el))

theorem fixedJoint (g:Medium w v z b c d e K)
    (h:GlobalRates (physicalMean g complete) n) :
    b*c*(n:ℝ)^4≤10^87*(b*c+K*joint d e) := by
  obtain ⟨bp,cp,_,p,q⟩:=g.lengths
  have kp:=g.bound
  have k:0≤K:=by linarith
  have bc:=mul_nonneg bp cp.le
  have s : 0≤max d e:=p.trans (le_max_left _ _)
  have pos:0≤K*joint d e:=by unfold joint;positivity
  by_cases a : b*c≤64*max d e
  · have t:=mul_le_mul a (fixedLog kp p q) (sq_nonneg _) (show 0≤64*max d e by positivity)
    have v:=mul_le_mul_of_nonneg_left (coarseGlobal g le_rfl le_rfl h) bc
    unfold joint at *
    linarith [mul_le_mul_of_nonneg_left t k]
  by_cases b₀ : d=0 ∨ e=0
  · have t:=fixedLog kp p q
    have v:=coarseGlobal g le_rfl le_rfl h
    have y : (scaleLog K d e)^2=0:=by
      apply le_antisymm _ (sq_nonneg _)
      rcases b₀ with m|m <;> simpa [m] using t
    rw [y] at v
    linarith [mul_le_mul_of_nonneg_left v bc]
  have dp:0<d:=by rcases p.eq_or_lt with e|e;exact False.elim (b₀ (.inl e.symm));exact e
  have ep:0<e:=by rcases q.eq_or_lt with e|e;exact False.elim (b₀ (.inr e.symm));exact e
  obtain ⟨ls,len,nd,opt⟩:=h
  have bound:=Prism.Horizon.fixedGlobal complete g dp ep
    (by linarith [le_max_left d e]) (by linarith [le_max_right d e])
    (le_max_left d e) (le_max_right d e) (RealRestart.canonical g) nd
    (fun x j=>globalIff.mpr (opt _ j))
  rw [len] at bound
  have l : (n:ℝ)≤1+((n-1:ℕ):ℝ) := by exact_mod_cast (show n≤1+(n-1) by omega)
  have j:=(pow_le_pow_left₀ (by positivity) l 4).trans
    (bridgeFourth (show 0≤((n-1:ℕ):ℝ) by positivity)).2
  unfold joint at *
  linarith [mul_le_mul_of_nonneg_left j bc]

#print axioms fixedJoint

end RealRestart
