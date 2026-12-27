import FixedUpper

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

variable {w v f:ℝ→ℝ}

/-- Each copy of a rate imposes another vanishing derivative.
The stationary values coincide and are no higher than the value at zero. -/
def Contacts (f:ℝ→ℝ) (n:ℕ):=
  ∃s:ℕ→ℝ,StationaryList f n s ∧ ∃a:ℝ, a≤f 0 ∧ ∀i,i<n → f (s i)=a

theorem asCritical (h:Contacts f n) : CriticalRates f n:=by
  obtain ⟨s,p,_⟩:=h
  exact ⟨s,p⟩

theorem coarseCritical (g:Medium w v f b c d e K) (dl:d≤L₁) (el:e≤L₂)
    (h:CriticalRates (physicalMean g complete) n) :
    (n:ℝ)^4≤10^85*(1+K*(scaleLog K L₁ L₂)^2) := by
  have p:=g.bound
  have a:=g.lengths.2.2.2.1
  have u:=g.lengths.2.2.2.2
  have kp : 0≤K:=by linarith
  have l : 0≤min K (min L₁ L₂):=le_min kp (le_min (a.trans dl) (u.trans el))
  have v : 0≤scaleLog K L₁ L₂:=Real.log_nonneg (by linarith)
  have j:= (bridgeFourth (show 0≤K^(1/4:ℝ)*Real.sqrt (scaleLog K L₁ L₂) by positivity)).2
  rw [quartic p v] at j
  have w:=pow_le_pow_left₀ (show 0≤(n:ℝ) by positivity)
    (countAt g dl el (.inr h)) 4
  rw [mul_pow,Phi] at w
  linarith [mul_nonneg kp (sq_nonneg (scaleLog K L₁ L₂))]

theorem commonJoint (g:Medium w v f b c d e K)
    (h:Contacts (physicalMean g complete) n) :
    b*c*(n:ℝ)^4≤10^87*(b*c+K*joint d e) := by
  obtain ⟨bp,cp,_,p,q⟩:=g.lengths
  have kp:=g.bound
  have k:0≤K:=by linarith
  have bc:=mul_nonneg bp cp.le
  have s : 0≤max d e:=p.trans (le_max_left _ _)
  have pos:0≤K*joint d e:=by unfold joint;positivity
  by_cases a : b*c≤64*max d e
  · have t:=mul_le_mul a (fixedLog kp p q) (sq_nonneg _) (show 0≤64*max d e by positivity)
    have v:=mul_le_mul_of_nonneg_left (coarseCritical g le_rfl le_rfl (asCritical h)) bc
    unfold joint at *
    linarith [mul_le_mul_of_nonneg_left t k]
  by_cases b₀ : d=0 ∨ e=0
  · have t:=fixedLog kp p q
    have v:=coarseCritical g le_rfl le_rfl (asCritical h)
    have y : (scaleLog K d e)^2=0:=by
      apply le_antisymm _ (sq_nonneg _)
      rcases b₀ with m|m <;> simpa [m] using t
    rw [y] at v
    linarith [mul_le_mul_of_nonneg_left v bc]
  have dp:0<d:=by rcases p.eq_or_lt with e|e;exact False.elim (b₀ (.inl e.symm));exact e
  have ep:0<e:=by rcases q.eq_or_lt with e|e;exact False.elim (b₀ (.inr e.symm));exact e

  obtain ⟨t,o,A,low,value⟩:=h
  have sol:=RealRestart.canonical g
  have roots:=fromList g o
  have level (i:ℕ) (l:i<n) : g.meanTable complete 0 (t i)=A:=by
    rw [←sol.positive _ (o.1 _ l),value i l]
  rw [sol.origin] at low
  have x:64*d≤b*c:=by linarith [le_max_left d e]
  have y:64*e≤b*c:=by linarith [le_max_right d e]
  have bound:=Prism.Horizon.smallIdeal complete g dp ep x y roots
    (fun i j=>Prism.Horizon.smallBalanced complete g dp ep x y i j roots level low)
    (le_max_left d e) (le_max_right d e)
  unfold joint at *
  linarith

#print axioms commonJoint

end Junction
end RealRestart
