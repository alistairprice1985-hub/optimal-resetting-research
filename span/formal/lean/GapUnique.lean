import GapArray

/-! The normalized mass is independent of a representation by at most m nodes.
This also applies when some of the weights vanish or some nodes coincide. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan
variable {m : ℕ} {ν : ℝ}

def tested (z : ArrayData m) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∑ i, z.2 i * eval (z.1 i) P
  map_add' P Q := by simp only [eval_add,mul_add,Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [smul_eq_C_mul, eval_C_mul, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem testedPowers {z : ArrayData m} (h : (asRule z).Matches ν (2*m))
    {k : ℕ} (hk : k < 2*m) :
    tested z (X^k) = (k.factorial:ℝ) * moment ν k := by
  change (∑ i, z.2 i * eval (z.1 i) (X^k)) = _
  rw [← h k hk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [asRule,term]
  rw [eval_pow,eval_X]
  have : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

theorem testedSame {z w : ArrayData m} (h : (asRule z).Matches ν (2*m))
    (g : (asRule w).Matches ν (2*m)) {P : ℝ[X]} (hd : P.natDegree < 2*m) :
    tested z P = tested w P := by
  rw [P.as_sum_range_C_mul_X_pow' hd,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [formC,formC,testedPowers h (Finset.mem_range.mp hk), testedPowers g (Finset.mem_range.mp hk)]

theorem massUnique (hm : 2 ≤ m) {z w : ArrayData m} (h : (asRule z).Matches ν (2*m))
    (g : (asRule w).Matches ν (2*m)) :
    (asRule z).mass = (asRule w).mass := by
  classical
  let a := Finset.univ.image z.1
  let b := Finset.univ.image w.1
  obtain ⟨P,hd,eq⟩ := interpolate (a ∪ b) exp
  have ca : a.card ≤ m := Finset.card_image_le.trans (by simp)
  have cb : b.card ≤ m := Finset.card_image_le.trans (by simp)
  have cc := Finset.card_union_le a b
  have he : tested z P = tested w P := testedSame h g (by omega)
  calc
    _ = tested z P := by
      change (∑ i, z.2 i * exp (z.1 i)) = ∑ i, z.2 i * eval (z.1 i) P
      apply Finset.sum_congr rfl
      intro i hi
      rw [eq _ (Finset.mem_union_left b (Finset.mem_image_of_mem z.1 hi))]
    _ = _ := he
    _ = _ := by
      change (∑ i, w.2 i * eval (w.1 i) P) = ∑ i, w.2 i * exp (w.1 i)
      apply Finset.sum_congr rfl
      intro i hi
      rw [eq _ (Finset.mem_union_right a (Finset.mem_image_of_mem w.1 hi))]

theorem zeroMass (hm : 2 ≤ m) {e : Endpoints m} {z : ArrayData m}
    (h : Admissible e 0 z) : (asRule z).mass = 0 := by
  have eq := h.1 0 (by omega)
  simp only [asRule,termZero,mul_one,moment,zero_mul] at eq
  have hz : ∀ i, z.2 i = 0 := by
    intro i
    have hi := Finset.single_le_sum (f:=z.2) (fun j _ => (h.2.2 j).1) (Finset.mem_univ i)
    exact le_antisymm (hi.trans eq.le) (h.2.2 i).1
  simp [Rule.mass,asRule,hz]

#print axioms massUnique
end BrownianSpan
