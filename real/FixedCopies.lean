import FixedMultiplicity

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

variable {w v f:ℝ→ℝ}

theorem contactMin (g:Medium w v f b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (h:Contacts (physicalMean g complete) n) :
    (n:ℝ)^4≤10^87*(1+K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))) := by
  obtain ⟨_,cp,_,p,q⟩:=g.lengths
  have k:0≤K:=le_trans zero_le_one g.bound
  rcases le_total ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)) with a|a
  · rw [min_eq_left a]
    linarith [coarseCritical g dl el (asCritical h),mul_nonneg k (sq_nonneg (scaleLog K L₁ L₂))]
  rw [min_eq_right a]
  have bc:=mul_pos bp cp
  apply (mul_le_mul_iff_left₀ bc).mp
  have v:=commonJoint g h
  have w:=mul_le_mul_of_nonneg_left (jointMono p q dl el) k
  have u:=(div_mul_cancel₀ (joint L₁ L₂) bc.ne')
  rw [mul_assoc (10^87:ℝ),add_mul,one_mul,mul_assoc K,u]
  linarith

theorem contactUpper (g:Medium w v f b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (h:Contacts (physicalMean g complete) n) :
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
  have l:(n:ℝ)^4≤10^87*(1+u):=contactMin g bp dl el h
  change (n:ℝ)≤10^22*(1+u^(1/4:ℝ))
  apply unquartic (by positivity)
  rw [mul_pow]
  linarith

#print axioms contactUpper

theorem globalCopies (g:Medium w v f b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    {s:ℕ→ℝ} (h:StationaryList (physicalMean g complete) n s)
    (all:∀i,i<n → IsMinOn (physicalMean g complete) (Set.Ici 0) (s i)) :
    (n:ℝ)≤10^22*fixedScale K b c L₁ L₂:=by
  apply contactUpper g bp dl el
  refine ⟨s,h,?_⟩
  by_cases q:0<n
  · have u:=(globalIff.mpr ⟨(h.1 _ q).le,all _ q⟩).2
    refine ⟨_,u 0 le_rfl,?_⟩
    intro i t
    have w:=(globalIff.mpr ⟨(h.1 _ t).le,all _ t⟩).2
    exact le_antisymm (w _ (h.1 0 q).le) (u _ (h.1 i t).le)
  exact ⟨_,le_rfl,fun _ _=>by omega⟩

#print axioms globalCopies

end Junction
end RealRestart
