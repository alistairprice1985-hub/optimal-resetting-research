import HighSpectrum
import HighAnchor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

theorem boundedLub (hc : CompleteUnit R) (S : R → Prop) (z : S 0)
    (pos : 0 < A) (h : ∀ x, S x → 0 ≤ x ∧ x ≤ A) :
    ∃ r, (∀ x, S x → x ≤ r) ∧ ∀ y, (∀ x, S x → x ≤ y) → r ≤ y := by
  let V := fun t => S (A*t)
  have v : V 0 := by unfold V; rw [show A*0=0 by grind]; exact z
  have b : ∀ t, V t → 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    have p := h _ ht
    exact ⟨(mul_le_mul_iff_of_pos_left pos).mp (by grind),
      (mul_le_mul_iff_of_pos_left pos).mp (by grind)⟩
  obtain ⟨r,u,l⟩ := hc V v b
  have t : ∀ y, A*(A⁻¹*y) = y := by
    intro y
    have := Field.inv_mul_cancel (a:=A) (by grind)
    grind
  refine ⟨A*r,?_,?_⟩
  · intro x hx
    have a := u (A⁻¹*x) (by unfold V; rw [t]; exact hx)
    have w := mul_le_mul_of_nonneg_left a (show 0 ≤ A by grind)
    rw [t] at w
    exact w
  · intro y hy
    have q := l (A⁻¹*y) (fun x hx =>
      (mul_le_mul_iff_of_pos_left pos).mp (by rw [t]; exact hy _ hx))
    have e := mul_le_mul_of_nonneg_left q (show 0 ≤ A by grind)
    rw [t] at e
    exact e

variable {v : Nat → R} {F : R → R}

/-- The sum-of-log-slopes threshold exists and is unique.
    No continuity of the infinite sum is assumed. -/
theorem scale (hc : CompleteUnit R) (hk : 1 ≤ K) (d : Spectrum K v F) :
    ∃ r, 0 < r ∧ 1 ≤ K*r ∧ r ≤ 384 ∧ 2*F r = 3 ∧
      (∀ s, 0 ≤ s → 2*F s = 3 → s = r) := by
  let S := fun x : R => 0 ≤ x ∧ 2*F x ≤ 3
  have p0 := d.traceBound (r:=0) (by grind)
  have z : S 0 := by unfold S; grind
  have h : ∀ x, S x → 0 ≤ x ∧ x ≤ 384 := by
    rintro x ⟨px,fx⟩
    refine ⟨px,?_⟩
    by_cases e : 384 < x
    · have := d.strict (show (0:R) ≤ 384 by grind) e
      have := d.large
      grind
    grind
  obtain ⟨r,u,l⟩ := boundedLub hc S z (by grind) h
  have le := l 384 (fun x hx => (h x hx).2)
  have pos : 0 < K := by grind
  have inv := inv_pos_iff.mpr pos
  have q := Field.inv_mul_cancel (a:=K) (by grind)
  have fi := d.traceBound (show 0 ≤ K⁻¹ by grind)
  have a := u K⁻¹ ⟨by grind,by grind⟩
  have rp : 0 < r := by grind
  have ru : 1 ≤ K*r := by have := mul_le_mul_of_nonneg_left a (show 0 ≤ K by grind); grind
  have upper : 2*F r ≤ 3 := by
    by_cases j : 3 < 2*F r
    · have ft : 0 < 2*F r := by grind
      have m : ∀ y : R, (2*F r)*(y*(2*F r)⁻¹)=y := by
        intro y
        have := Field.inv_mul_cancel (a:=2*F r) (by grind)
        grind
      have bound : ∀ x, S x → x ≤ (3*r)*(2*F r)⁻¹ := by
        intro x hx
        rcases hx with ⟨xn,xx⟩
        by_cases f : x=0
        · rw [f]
          have := mul_pos (show 0 < 3*r by grind) (inv_pos_iff.mpr ft)
          grind
        have e := d.ratio (show 0 < x by grind) (u x ⟨xn,xx⟩)
        have w := mul_le_mul_of_nonneg_left xx (show 0 ≤ r by grind)
        apply (mul_le_mul_iff_of_pos_left ft).mp
        rw [m]
        grind
      have y := mul_le_mul_of_nonneg_left (l _ bound) (show 0 ≤ 2*F r by grind)
      rw [m] at y
      have := mul_lt_mul_of_pos_right j rp
      grind
    grind
  have eq : 2*F r = 3 := by
    by_cases j : 2*F r < 3
    · let s := r + r*(3-2*F r)*(4:R)⁻¹
      have t : r < s := by
        have := mul_pos (mul_pos rp (show 0 < 3-2*F r by grind))
          (inv_pos_iff.mpr (show (0:R) < 4 by grind))
        unfold s; grind
      have g : 4*s = 4*r + r*(3-2*F r) := by
        have := Field.inv_mul_cancel (a:=(4:R)) (by grind)
        unfold s; grind
      have m := d.ratio rp (show r ≤ s by grind)
      have w := mul_le_mul_of_nonneg_left (show 2*F r ≤ 4 by grind) (show 0 ≤ s-r by grind)
      have st : S s := by
        refine ⟨by grind,(mul_le_mul_iff_of_pos_left rp).mp ?_⟩
        have g1 : 4*s ≤ 4*r + r*(3-2*F r) := by rw [g]; exact le_refl _
        grind
      have := u _ st
      grind
    grind
  refine ⟨r,rp,ru,le,eq,?_⟩
  intro s ns es
  rcases LinearOrder.trichotomy s r with e|e|e
  · have := d.strict ns e; grind
  · exact e
  have := d.strict (show 0 ≤ r by grind) e
  grind

theorem highRates {M : R → Jet R} (hc : CompleteUnit R) (hk : 1 ≤ K)
    (d : Spectrum K v F) (path : ∀ r, 0 < r → Transfer r (F r) (M r)) :
    ∃ r, 0 < r ∧ 1 ≤ K*r ∧ r ≤ 384 ∧ 2*F r = 3 ∧
      ∀ s, r ≤ s → 0 < (M s).v ∧ (M s).v ≤ 2*s*(M s).d ∧ 0 < (M s).d := by
  obtain ⟨r,p,l,h,e,_⟩ := scale hc hk d
  refine ⟨r,p,l,h,e,?_⟩
  intro s hs
  have := d.mono (show 0 ≤ r by grind) hs
  exact anchor (by grind) (path s (by grind)) (by grind)

#print axioms highRates

end High
