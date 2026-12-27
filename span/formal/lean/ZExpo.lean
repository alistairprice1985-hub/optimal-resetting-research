import ZCounts

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

def lap {ι : Type} (s : Finset ι) (x p : ι → ℝ) (q : ℝ) :=
  ∑ i ∈ s, p i * exp (-x i*q)

variable {ι : Type} {f g : ℝ → ℝ}

theorem smoothLap (s : Finset ι) (x p : ι → ℝ) : Smooth (lap s x p) := by
  unfold lap Smooth
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem shiftLap (s : Finset ι) (x p : ι → ℝ) (a : ℝ) :
    shift a (lap s x p) = lap s x (fun i => p i*(a-x i)) := by
  funext q
  have h : HasDerivAt (lap s x p)
      (∑ i ∈ s, p i * (exp (-x i*q) * (-x i * 1))) q := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (((hasDerivAt_id' q).const_mul (-x i)).exp).const_mul (p i)
  simp only [shift,Pi.add_apply,h.deriv,lap,mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (by intro i _; ring)

def factors (L : List ℝ) (v : ℝ) := (L.map (fun a => a - v)).prod

theorem killLap (L : List ℝ) (s : Finset ι) (x p : ι → ℝ) :
    kill L (lap s x p) = lap s x (fun i => p i * factors L (x i)) := by
  induction L generalizing p with
  | nil => simp [kill,factors]
  | cons a L ih =>
    rw [kill,shiftLap,ih]
    simp [factors,mul_assoc]

theorem factors_append (L R : List ℝ) (x : ℝ) :
    factors (L++R) x = factors L x * factors R x := by
  simp [factors]

@[simp] theorem zero_factors {L : List ℝ} {x : ℝ} :
    factors L x = 0 ↔ x ∈ L := by
  simp [factors, List.prod_eq_zero_iff,sub_eq_zero]


theorem kill_sub (L : List ℝ) (u : Smooth f) (v : Smooth g) :
    kill L (f-g) = kill L f - kill L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons a L ih =>
    have s : shift a (f-g) = shift a f - shift a g := by
      funext q
      have d := ((contDiff_infty_iff_deriv.mp u).1 q).hasDerivAt.sub
        ((contDiff_infty_iff_deriv.mp v).1 q).hasDerivAt
      simp only [shift,Pi.add_apply,Pi.sub_apply,d.deriv]
      ring
    rw [kill,s,ih (smooth_shift u a) (smooth_shift v a),kill,kill]

theorem kill_smul (L : List ℝ) (u : Smooth f) (r : ℝ) :
    kill L (fun t => r*f t) = fun t => r*kill L f t := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    have s : shift a (fun t => r*f t) = fun t => r*shift a f t := by
      funext q
      have d := ((contDiff_infty_iff_deriv.mp u).1 q).hasDerivAt.const_mul r
      simp only [shift,Pi.add_apply,d.deriv]
      ring
    rw [kill,s,ih (smooth_shift u a)]
    rfl

theorem kill_pos_sq (L : List ℝ) (s : Finset ι) (x p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (i : ι) (hi : i ∈ s) (hpos : 0 < p i)
    (hoff : x i ∉ L) (q : ℝ) :
    0 < kill (L++L) (lap s x p) q := by
  rw [killLap]
  apply Finset.sum_pos'
  · intro j hj
    dsimp only
    rw [factors_append,← sq]
    have h := hp j hj
    positivity
  · refine ⟨i,hi,?_⟩
    dsimp only
    rw [factors_append,← sq]
    exact mul_pos (mul_pos hpos (sq_pos_of_ne_zero (mt zero_factors.mp hoff))) (exp_pos _)


def F (s : Finset ℝ) (p : ℝ → ℝ) := lap s id p

theorem smoothF (s : Finset ℝ) (p : ℝ → ℝ) : Smooth (F s p) :=
  smoothLap s id p

theorem vanishF (s : Finset ℝ) (p : ℝ → ℝ) (q : ℝ) :
    kill (s.toList++s.toList) (F s p) q = 0 := by
  unfold F
  rw [killLap]
  refine sum_eq_zero ?_
  intro i hi
  have e : factors (s.toList ++ s.toList) (id i) = 0 := by simpa using hi
  dsimp only
  rw [e,mul_zero,zero_mul]

theorem weakF (L : List ℝ) (s : Finset ℝ) (p : ℝ → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (q : ℝ) :
    0 ≤ kill (L++L) (F s p) q := by
  unfold F
  rw [killLap]
  apply sum_nonneg
  intro i hi
  dsimp only
  rw [factors_append,← sq]
  have u := hp i hi
  positivity

theorem productLap (s t : Finset ℝ) (p w : ℝ → ℝ) :
    F s p * F t w =
      lap (s ×ˢ t) (fun i => i.1 + i.2) (fun i => p i.1 * w i.2) := by
  funext q
  simp only [F,lap,Pi.mul_apply,id_eq,Finset.sum_mul_sum,Finset.sum_product]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  simp only [neg_add,add_mul,exp_add]
  ring

end ResetSpanCheck

