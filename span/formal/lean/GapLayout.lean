import GapConnect

/-! A normalized finite law matching the first 2m sine moments. -/
noncomputable section
open Real Set
namespace BrownianSpan

structure Layout (m : ℕ) where
  x : Fin m → ℝ
  p : Fin m → ℝ
  inj : Function.Injective x
  pos : ∀ i, 0 < x i
  prob : ∀ i, 0 < p i
  total : ∑ i, p i = 1

variable {m : ℕ}

def Layout.tilt (a : Layout m) : Rule (Fin m) :=
  ⟨Finset.univ,fun i => a.p i * exp (-a.x i),a.x⟩

def Layout.transform (a : Layout m) (q : ℝ) :=
  ∑ i, a.p i * exp (-q * a.x i)

theorem Layout.transformPos (a : Layout m) (hm : 0 < m) (q : ℝ) :
    0 < a.transform q := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (a.prob i) (exp_pos _)) Finset.univ_nonempty

def Layout.time (a : Layout m) (q : ℝ) :=
  (1-a.transform q) / (q^2*a.transform q)

theorem finiteLayout (e : Endpoints m) (hm : 2 ≤ m) :
    ∃ ν ∈ Ioo 0 (tiltBound m), ∃ a : Layout m,
      (∀ i, floorNode e ≤ a.x i ∧ a.x i ≤ e.b) ∧
      (∀ i j, a.x i / a.x j < e.v/e.ℓ) ∧ a.tilt.Matches ν (2*m) := by
  obtain ⟨ν,hν,z,hz,inj,w,eq⟩ := normalizedArray e hm
  let a : Layout m := ⟨z.1,fun i => z.2 i * exp (z.1 i),inj,
    fun i => (floorPos e hm).trans_le (hz.2.1 i).1,fun i => mul_pos (w i) (exp_pos _),eq⟩
  refine ⟨ν,hν,a,hz.2.1,?_,?_⟩
  · intro i j
    have h : a.x i / a.x j ≤ e.b/floorNode e :=
      div_le_div₀ e.oldPos.le (hz.2.1 i).2 (floorPos e hm) (hz.2.1 j).1
    exact h.trans_lt (e.compare hm)
  · have eqR : a.tilt = asRule z := by
      simp only [Layout.tilt,a,asRule,mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
    rw [eqR]
    exact hz.1

#print axioms finiteLayout
end BrownianSpan

