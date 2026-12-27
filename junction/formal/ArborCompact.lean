import RegParts
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

theorem localLow (h : Pr L F f) (hc : CompleteUnit R) (hx : Inside L x) (q : a<F x) :
    ∃ d, 0<d ∧ ∀ y, Inside L y → x-d<y → y<x+d → a<F y := by
  obtain ⟨K,k,b⟩ := h.ok.bound
  have p : 0<K+1 := by grind
  let d := (F x-a)*(K+1)⁻¹
  have m : 0<d := mul_pos (by grind) (inv_pos_iff.mpr p)
  have e : d*(K+1)=F x-a := by
    unfold d
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  refine ⟨d,m,?_⟩
  intro y hy l r
  by_cases j : x≤y
  · have := h.lip hc b hx.1 j hy.2
    have := mul_le_mul_of_nonneg_left (show y-x≤d by grind) (le_of_lt k)
    grind
  have := h.lip hc b hy.1 (show y≤x by grind) hx.2
  have := mul_le_mul_of_nonneg_left (show x-y≤d by grind) (le_of_lt k)
  grind

theorem localHigh (h : Pr L F f) (hc : CompleteUnit R) (hx : Inside L x) (q : F x<a) :
    ∃ d, 0<d ∧ ∀ y, Inside L y → x-d<y → y<x+d → F y<a := by
  obtain ⟨K,k,b⟩ := h.ok.bound
  have p : 0<K+1 := by grind
  let d := (a-F x)*(K+1)⁻¹
  have m : 0<d := mul_pos (by grind) (inv_pos_iff.mpr p)
  have e : d*(K+1)=a-F x := by
    unfold d
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  refine ⟨d,m,?_⟩
  intro y hy l r
  by_cases j : x≤y
  · have := h.lip hc b hx.1 j hy.2
    have := mul_le_mul_of_nonneg_left (show y-x≤d by grind) (le_of_lt k)
    grind
  have := h.lip hc b hy.1 (show y≤x by grind) hx.2
  have := mul_le_mul_of_nonneg_left (show x-y≤d by grind) (le_of_lt k)
  grind

theorem attain (h : Pr L F f) (hc : CompleteUnit R) (l : 0≤L) :
    ∃ x, Inside L x ∧ ∀ y, Inside L y → F x ≤ F y := by
  by_cases e : L=0
  · subst L
    exact ⟨0,⟨l,l⟩,by intro y hy; unfold Inside at hy; grind⟩
  have p : 0<L := by grind
  have inside : ∀ x, 0≤x → x≤1 → Inside L (L*x) :=
    fun x a b => ⟨mul_nonneg l a,by have := mul_le_mul_of_nonneg_left b l; grind⟩
  have q : Attains (fun x => F (L*x)) := by
    apply extreme hc
    intro x y a b t
    obtain ⟨d,w,g⟩ := localLow h hc (inside x a b) t
    have z : L*(d*L⁻¹)=d := by
      rw [CommSemiring.mul_comm d,←Semiring.mul_assoc,Field.mul_inv_cancel e,Semiring.one_mul]
    refine ⟨d*L⁻¹,mul_pos w (inv_pos_iff.mpr p),?_⟩
    intro y i j u v
    have := mul_lt_mul_of_pos_left u p
    have := mul_lt_mul_of_pos_left v p
    exact g _ (inside y i j) (by grind) (by grind)
  obtain ⟨x,a,b,t⟩ := q
  refine ⟨_,inside x a b,?_⟩
  intro y hy
  have z : L*(y*L⁻¹)=y := by
    rw [CommSemiring.mul_comm y,←Semiring.mul_assoc,Field.mul_inv_cancel e,Semiring.one_mul]
  have r := t _ (mul_nonneg hy.1 (le_of_lt (inv_pos_iff.mpr p)))
    ((mul_le_mul_iff_of_pos_left p).mp (by have := hy.2; grind))
  change F (L*x) ≤ F (L*(y*L⁻¹)) at r
  rw [z] at r
  exact r

end Arbor
