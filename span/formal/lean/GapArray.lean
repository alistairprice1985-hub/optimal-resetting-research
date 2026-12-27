import GapQuadrature
import GapForms
import GapLaplace
import GapMass

/-! Finite sine quadrature arrays and their admissible node interval. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan

abbrev ArrayData (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)
variable {m : ℕ}

def asRule (z : ArrayData m) : Rule (Fin m) := ⟨Finset.univ,z.2,z.1⟩

def floorNode (e : Endpoints m) := e.ℓ * (1-tiltBound m * e.ℓ/π)

theorem floorPos (e : Endpoints m) (hm : 2 ≤ m) : 0 < floorNode e :=
  mul_pos e.firstPos (capPos hm (tiltPositive hm).le le_rfl
    (e.ordered.trans (e.rightBound hm).le))

def Admissible (e : Endpoints m) (ν : ℝ) (z : ArrayData m) : Prop :=
  (asRule z).Matches ν (2*m) ∧
  (∀ i, floorNode e ≤ z.1 i ∧ z.1 i ≤ e.b) ∧
  (∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ 1)

private theorem rawMoments {s : Finset ℝ} {ν : ℝ} (hs : s.card = m)
    (ho : orthogonal (sincWeight ν).w s) (k : ℕ) (hk : k < 2*m) :
    ∑ x ∈ s, (ν^2 * quadratureWeight (sincWeight ν).w s x) * term k x = moment ν k := by
  have deg : ((X:ℝ[X])^k).natDegree < 2*s.card := by simpa [hs]
  have h := sineMoment ν k
  rw [quadratureExact ho deg,Finset.mul_sum] at h
  have q : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  apply mul_left_cancel₀ q
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_pow,eval_X,term]
  field_simp

private theorem arrWeightBound {ν : ℝ} {z : ArrayData m} (hm : 2 ≤ m)
    (rule : (asRule z).Matches ν (2*m)) (hw : ∀ i, 0 ≤ z.2 i) (i : Fin m) : z.2 i ≤ 1 := by
  have h := rule 0 (by omega)
  simp only [asRule,termZero,mul_one] at h
  have e := coefDiff ν 0
  simp only [coefZero] at e
  have p : 0 ≤ coef ν 1 := by
    simp only [coef,pow_one,Nat.cast_one,one_mul]
    exact mul_self_nonneg _
  have step : z.2 i ≤ ∑ j, z.2 j :=
    Finset.single_le_sum (f:=z.2) (fun j _ => hw j) (Finset.mem_univ i)
  linarith only [h,e,p,step]


theorem arraysExist (e : Endpoints m) (hm : 2 ≤ m) {ν : ℝ} (hp : 0 ≤ ν)
    (hv : ν ≤ tiltBound m) :
    ∃ z : ArrayData m, Admissible e ν z ∧ Function.Injective z.1 ∧
      (0 < ν → ∀ i, 0 < z.2 i) := by
  let L := (sincWeight ν).w
  have pos : strictForm L m := fun _ hd hz => Endpoints.formPositive hm hp hv hd hz
  obtain ⟨s,hs,ho⟩ := orthogonalExist pos (le_refl m)
  have ray : ∀ P : ℝ[X], P.natDegree < m →
      e.ℓ*(1-ν*e.ℓ/π) * L (P^2) ≤ L (X*P^2) ∧ L (X*P^2) ≤ e.b * L (P^2) :=
    fun _ hd => ⟨e.formLower hm hp hv hd,e.formUpper hm hp hv hd⟩
  let a : Fin m ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let z : ArrayData m := ⟨fun i => a i, fun i => ν^2 * quadratureWeight L s (a i)⟩
  have matched : (asRule z).Matches ν (2*m) := by
    intro k hk
    let f := fun x => (ν^2 * quadratureWeight L s x) * term k x
    have eq := a.sum_comp (fun x => f (x:ℝ))
    change ∑ i, f (a i) = _
    rw [eq]
    exact (Finset.sum_attach s f).trans (rawMoments hs ho k hk)
  have hw : ∀ i, 0 ≤ z.2 i := fun i => mul_nonneg (sq_nonneg _)
    (quadratureWeightPos pos hs (a i).property).le
  refine ⟨z,⟨matched,?_,fun i => ⟨hw i,arrWeightBound hm matched hw i⟩⟩,?_,?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := nodeBounds ho pos hs ray (a i).property
    refine ⟨le_trans ?_ lo,hi⟩
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv e.firstPos.le) pi_pos.le) 1) e.firstPos.le
  · intro i j he
    exact a.injective (Subtype.ext he)
  · intro h i
    exact mul_pos (sq_pos_of_pos h) (quadratureWeightPos pos hs (a i).property)

#print axioms arraysExist
end BrownianSpan
