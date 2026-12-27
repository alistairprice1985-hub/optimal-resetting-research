import CoreIntegralShape

/-!
The two sign conditions of Section 6 follow solely from interpolation.
No sign assumption on either exponential coefficient is needed.
-/
noncomputable section
open Set Polynomial Real Filter Topology
namespace BrownianSpan.Obstruction

variable {S : Finset ℝ} {s a B b : ℝ} {P : ℝ[X]}

theorem probeShape (sp : 0 < s) (ab : a < B) (left : a ∈ S) (right : B ∈ S)
    (range : ∀ t ∈ S, t ∈ Icc a B)
    (deg : P.natDegree < 2*S.card - 3)
    (inter : ∀ t ∈ S, probe s b P t = 1)
    (inner : ∀ t ∈ S, a < t → t < B → deriv (fun x => 1-probe s b P x) t = 0) :
    ConvexOn ℝ (Icc 0 a) (fun x => 1-probe s b P x) ∧
    ∀ t, a ≤ t → 0 ≤ probe s b P t := by
  let Q := P-derivative P
  let R := Q-derivative Q
  let h := fun x => 1-probe s b P x
  let f := probe s (s*b) Q
  let g := fun x => -probe s (s*(s*b)) R x
  have d (t : ℝ) : HasDerivAt h (f t) t := gapDeriv b P s t
  have d' (t : ℝ) : HasDerivAt f (g t) t := probeDeriv (s*b) Q s t
  have zero (t : ℝ) (ht : t ∈ S) : h t = 0 := sub_eq_zero.mpr (inter _ ht).symm
  have endH : Tendsto h atTop (𝓝 1) := by
    simpa only [sub_zero] using (probeZero b P sp).const_sub 1
  have endF : Tendsto f atTop (𝓝 0) := probeZero _ _ sp
  obtain ⟨t,ht,hp⟩ := ((eventually_gt_atTop B).and
    (endH.eventually (lt_mem_nhds zero_lt_one))).exists
  obtain ⟨y,_,eq⟩ := rise d ht
  have fy : 0 < f y := pos_of_mul_pos_left
    (eq ▸ sub_pos.mpr ((zero B right).trans_lt hp)) (sub_pos.mpr ht).le
  obtain ⟨u,yu,hu⟩ := ((eventually_gt_atTop y).and
    (endF.eventually (gt_mem_nhds fy))).exists
  obtain ⟨v,_,ev⟩ := rise d' yu
  have gv : g v < 0 :=
    neg_of_mul_neg_left (ev ▸ sub_neg.mpr hu) (sub_pos.mpr yu).le
  have q : Q.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_derivative_le P).trans (Nat.sub_le _ _)))
  have r : R.natDegree ≤ Q.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_derivative_le Q).trans (Nat.sub_le _ _)))
  have fit : Fit h f g S a B := by
    refine ⟨ab,left,right,range,zero,?_,d,d',(probeContinuous _ _ _).neg,endH,endF,?_,?_⟩
    · intro x hx ax xb
      exact (d x).deriv.symm.trans (inner x hx ax xb)
    · exact probeCount (.inr (q.trans_lt deg)) ⟨y,fy.ne'⟩
    · have vne : probe s (s*(s*b)) R v ≠ 0 := by
        intro hz
        simp [g,hz] at gv
      have c := probeCount (.inr (r.trans_lt (q.trans_lt deg))) ⟨v,vne⟩
      exact fun T hz => c T (fun x hx => neg_eq_zero.mp (hz x hx))
  refine ⟨fit.convex,?_⟩
  intro t at'
  have val : 1-probe s b P t ≤ 1 := fit.afterLeft at'
  linarith only [val]

#print axioms probeShape
end BrownianSpan.Obstruction
