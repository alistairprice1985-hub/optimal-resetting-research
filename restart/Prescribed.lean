import Knots
import Endpoint
import UniversalGenerator
import Minimal

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Mixture Universal
namespace Prescription
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem sameWeights (ws : List R) : affine (0:R) ws ws = ws := by
  have h := zero_lt_one (R:=R)
  have iv := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (_ :: affine (0:R) xs xs) = _
    rw [ih]
    grind

/-- Exact gap factorization, with a positive factor at *every* nonnegative
    rate. The mean itself is characterized by the serial first-step system. -/
theorem interpolate {d : Nat} (hd : 1 ≤ d) {p : R → R}
    (hp : Norm d 3 p) (hn : p (-1) = (-1:R)^d) :
    let a := rate (R:=R) d
    let e := eps (R:=R) d
    0 < a ∧ 0 < e ∧
    ∃ (ws : List R) (M : R → R), ws.length = d+1 ∧
      (∀ w ∈ ws, 0 < w) ∧ ws.sum = 1 ∧
      (∀ r : R, 0 ≤ r → ∀ y : R, steps a r y 0 ws = y ↔ y = M r) ∧
      ∀ r : R, 0 ≤ r → ∃ A : R, 0 < A ∧ (M r - 1)*A = e*p r := by
  classical
  let a := rate (R:=R) d
  let e := eps (R:=R) d
  obtain ⟨he,ha,ws,len,pos,sum,ev⟩ := generator hd hp hn
  refine ⟨ha,he,ws,Upper.objective a ws ws 0,len,pos,sum,?_,?_⟩
  · intro r hr y
    have hh := uniqueMean ha hr ws ws 0 y (by rw [sameWeights]; exact sum)
      (by rw [sameWeights]; exact pos)
    rw [sameWeights] at hh
    exact hh
  · intro r hr
    by_cases h : r = 0
    · subst r
      have h2 := twoPow (R:=R) d
      have ho := zero_lt_one (R:=R)
      refine ⟨a*2^d,mul_pos ha (by grind),?_⟩
      simp only [Upper.objective, sameWeights, if_true]
      exact extendGap ha sum hp ev
    · obtain ⟨_,ap,eq⟩ := ev r (by grind)
      refine ⟨_,ap,?_⟩
      simp only [Upper.objective, sameWeights,if_neg h]
      exact eq

/-- Realize an arbitrary finite multiset of nonnegative unit-level crossings. -/
theorem crossings (xs : List R) (hx : 1 ≤ xs.length) (hn : ∀ x ∈ xs, 0 ≤ x) :
    let a := rate (R:=R) xs.length
    0 < a ∧ ∃ (ws : List R) (M : R → R), ws.length=xs.length+1 ∧
      (∀ w ∈ ws, 0 < w) ∧ ws.sum = 1 ∧
      (∀ r : R, 0 ≤ r → ∀ y : R, steps a r y 0 ws = y ↔ y = M r) ∧
      ∀ r : R, 0 ≤ r → (M r = 1 ↔ r ∈ xs) ∧ (1 ≤ M r ↔ 0 ≤ factors xs r) := by
  obtain ⟨ha,he,ws,M,len,pos,sum,unique,gap⟩ :=
    interpolate hx ((knotNorm hn).grow (show (1:R) ≤ 3 by grind)) (normalized hn)
  refine ⟨ha,ws,M,len,pos,sum,unique,?_⟩
  intro r hr
  obtain ⟨A,hA,eq⟩ := gap r hr
  have hz := zeroIff hn r
  have sign := mul_le_mul_iff_of_pos_right (a:=0) (b:=M r-1) hA
  have sign' := mul_le_mul_iff_of_pos_left (a:=0) (b:=factors xs r) he
  grind

theorem above (xs : List R) : ∃ y : R, 0 < y ∧ ∀ x ∈ xs, x < y := by
  have ho := zero_lt_one (R:=R)
  induction xs with
  | nil => exact ⟨1,ho,by simp⟩
  | cons a xs ih =>
    obtain ⟨y,h,u⟩ := ih
    by_cases a0 : a ≤ 0
    · refine ⟨y,h,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with q|q
      · grind
      exact u x q
    · refine ⟨a+y,by grind,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with q|q
      · grind
      have := u x q
      grind

/-- One generator is chosen before the optimizer list. The optional
    boundary optimum at zero consumes exactly one additional state.
    Minimal.states gives the matching lower bound for distinct inputs. -/
theorem prescribed (k : Nat) (z : Bool) (nonempty : 1 ≤ k + z.toNat) :
    ∃ a : R, 0 < a ∧ ∀ xs : List R, xs.length=k → (∀ x ∈ xs, 0 < x) →
    ∃ (ws : List R) (M : R → R), ws.length=2*k+z.toNat+1 ∧
      (∀ w ∈ ws, 0 < w) ∧ ws.sum = 1 ∧
      (∀ r : R, 0 ≤ r → ∀ y : R, steps a r y 0 ws = y ↔ y = M r) ∧
      (∀ r : R, 0 ≤ r → 1 ≤ M r ∧ (M r = 1 ↔ r ∈ xs ∨ (z = true ∧ r = 0))) ∧
      (∃ r : R, 0 < r ∧ 1 < M r) ∧
      ∀ r : R, Sharp.Minimizes M r ↔ r ∈ xs ∨ (z = true ∧ r = 0) := by
  let d := 2*k+z.toNat
  have hd : 1 ≤ d := by unfold d; omega
  have ha : 0 < rate (R:=R) d := by
    cases he : d with
    | zero => omega
    | succ j => exact (parameters (R:=R) j).2.1
  refine ⟨rate d,ha,?_⟩
  intro xs lx hx
  have l : (withZero z xs).length = d := by rw [lengthKnots,lx]
  have nn : ∀ r ∈ withZero z xs, 0 ≤ r := by
    intro r h
    rcases (knotsMem z xs r).mp h with q|q
    · have := hx r q; grind
    · grind
  have proof := crossings (withZero z xs) (by omega) nn
  rw [l] at proof
  obtain ⟨_,ws,M,len,pos,sum,uniq,ev⟩ := proof
  have lo (r : R) (hr : 0 ≤ r) : 1 ≤ M r := (ev r hr).2.mpr (knotsNonneg z xs hr)
  have eq (r : R) (hr : 0 ≤ r) := (ev r hr).1.trans (knotsMem z xs r)
  refine ⟨ws,M,len,pos,sum,uniq,fun r hr => ⟨lo r hr,eq r hr⟩,?_,?_⟩
  · obtain ⟨y,hy,by'⟩ := above xs
    have y0 : 0 ≤ y := by grind
    have nmem : y ∉ xs := by intro m; have := by' y m; grind
    have := lo y y0
    have := eq y y0
    exact ⟨y,hy,by grind⟩
  · have hit : ∃ y, y ∈ withZero z xs := by
      cases e : withZero z xs with
      | nil => rw [e,List.length_nil] at l; omega
      | cons y ys => exact ⟨y,by simp⟩
    obtain ⟨y,hy⟩ := hit
    have y0 := nn y hy
    have val := (ev y y0).1.mpr hy
    intro r
    constructor
    · rintro ⟨hr,minR⟩
      have := minR y y0
      have := lo r hr
      exact (eq r hr).mp (by grind)
    · intro rhs
      have hr := nn _ ((knotsMem z xs r).mpr rhs)
      have e := (eq r hr).mpr rhs
      refine ⟨hr,?_⟩
      intro u hu
      rw [e]; exact lo u hu

#print axioms interpolate
#print axioms prescribed
end Prescription
