import GapBase

/-! A sign test for interlacing at a finite ordered set of points. -/
noncomputable section
open Polynomial Set
namespace BrownianSpan

private theorem separateRoots {s : Finset ℝ} {P : ℝ[X]} {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (adj : ∀ u ∈ s, u < b → u ≤ a)
    (test : ∀ x ∈ s, 0 < eval x P * eval x (selector s x)) :
    ∃ c ∈ Ioo a b, eval c P = 0 := by
  classical
  let u := (s.erase b).erase a
  let Q := P * base u
  have eqb : selector s b = (X-C a) * base u :=
    baseAt (Finset.mem_erase.mpr ⟨hab.ne,ha⟩ : a ∈ s.erase b)
  have eqa : selector s a = (X-C b) * base u := by
    have h := baseAt (Finset.mem_erase.mpr ⟨hab.ne',hb⟩ : b ∈ s.erase a)
    dsimp only [u]
    rw [Finset.erase_right_comm]
    exact h
  have va := test a ha
  have vb := test b hb
  rw [eqa, eval_mul,eval_sub,eval_X,eval_C,mul_left_comm] at va
  rw [eqb, eval_mul,eval_sub,eval_X,eval_C,mul_left_comm] at vb
  have hx : eval a Q < 0 := by
    rw [show Q = P*base u from rfl,eval_mul]
    by_contra! h
    exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab.le) h) va
  have hy : 0 < eval b Q := by
    rw [show Q = P*base u from rfl,eval_mul]
    by_contra! h
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) h) vb
  have ct : Continuous (fun t : ℝ => eval t Q) :=
    continuous_iff_continuousAt.mpr (fun t => (Q.hasDerivAt t).continuousAt)
  obtain ⟨c,hc,eq⟩ := intermediate_value_Icc hab.le ct.continuousOn
    (show 0 ∈ Icc (eval a Q) (eval b Q) from ⟨hx.le,hy.le⟩)
  change eval c Q = 0 at eq
  have lo : a < c := hc.1.lt_of_ne (by intro e; subst c; exact hx.ne eq)
  have hi : c < b := hc.2.lt_of_ne (by intro e; subst c; exact hy.ne' eq)
  have off : c ∉ u := fun h => (not_le.mpr lo) (adj c
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) hi)
  rw [show Q = P*base u from rfl,eval_mul] at eq
  exact ⟨c,⟨lo,hi⟩,(mul_eq_zero.mp eq).resolve_right (baseOff off)⟩

theorem interlace {s : Finset ℝ} {P : ℝ[X]} (hs : s.Nonempty)
    (test : ∀ x ∈ s, 0 < eval x P * eval x (selector s x)) :
    ∃ r : Finset ℝ, r.card = s.card-1 ∧ ∀ c ∈ r, eval c P = 0 := by
  classical
  let v := s.erase (s.min' hs)
  have next : ∀ x ∈ v, ∃ c, c < x ∧ eval c P = 0 ∧ ∀ y ∈ s, y < x → y < c := by
    intro x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    let t := s.filter (· < x)
    have nt : t.Nonempty := ⟨s.min' hs, Finset.mem_filter.mpr
      ⟨s.min'_mem hs,lt_of_le_of_ne (s.min'_le x mem) ne.symm⟩⟩
    have hi := Finset.mem_filter.mp (t.max'_mem nt)
    have adj : ∀ y ∈ s, y < x → y ≤ t.max' nt :=
      fun y hy yh => t.le_max' y (Finset.mem_filter.mpr ⟨hy,yh⟩)
    obtain ⟨c,hc,eq⟩ := separateRoots hi.1 mem hi.2 adj test
    exact ⟨c,hc.2,eq,fun y hy yh => (adj y hy yh).trans_lt hc.1⟩
  let f : ℝ → ℝ := fun x => if hx : x ∈ v then Classical.choose (next x hx) else 0
  have spec : ∀ x ∈ v, f x < x ∧ eval (f x) P = 0 ∧ ∀ y ∈ s, y < x → y < f x := by
    intro x hx
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (next x hx)
  have inc : StrictMonoOn f (↑v : Set ℝ) := by
    intro x hx y hy hxy
    exact (spec x hx).1.trans ((spec y hy).2.2 x (Finset.mem_of_mem_erase hx) hxy)
  refine ⟨v.image f, ?_,?_⟩
  · rw [Finset.card_image_iff.mpr inc.injOn]
    exact Finset.card_erase_of_mem (s.min'_mem hs)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact (spec x hx).2.1

#print axioms interlace
end BrownianSpan
