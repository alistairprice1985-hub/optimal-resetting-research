import TransientRestart
import Compact
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}


/-- Expected accumulated holding time over at most n further jumps.
    The missing row mass corresponds to absorption, with no continuation. -/
def truncated (xs : List Nat) (K : Matrix R) (h : Nat → R) : Nat → Nat → R
  | 0 => fun _ => 0
  | n+1 => fun i => h i + act xs K (truncated xs K h n) i

def Stopped (xs : List Nat) (K : Matrix R) :=
  (∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ K i j) ∧
  ∀ i ∈ xs, act xs K (fun _ => 1) i ≤ 1

def Converges (s : Nat → R) (z : R) :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → 0 ≤ z - s n ∧ z - s n < ε

theorem arch (hc : CompleteUnit R) (x : R) (hx : 0 < x) :
    ∃ n : Nat, x < (n:R) := by
  apply Classical.byContradiction
  intro no
  let S := fun y : R => ∃ n : Nat, y = (n:R)*x⁻¹
  have z : S 0 := ⟨0,by rw [Semiring.natCast_zero]; grind⟩
  have b : ∀ y, S y → 0 ≤ y ∧ y ≤ 1 := by
    rintro y ⟨n,rfl⟩
    have hn : 0 ≤ (n:R) := by
      induction n with
      | zero => rw [Semiring.natCast_zero]; grind
      | succ n ih => rw [Semiring.natCast_succ]; have := zero_lt_one (R:=R); grind
    have up : (n:R) ≤ x := by
      by_cases h : x < (n:R)
      · exact False.elim (no ⟨n,h⟩)
      grind
    have pos := inv_pos_iff.mpr hx
    have m := mul_le_mul_of_nonneg_right up (show 0 ≤ x⁻¹ by grind)
    have := Field.inv_mul_cancel (a:=x) (by grind)
    exact ⟨mul_nonneg hn (by grind),by grind⟩
  obtain ⟨s,h,ls⟩ := hc S z b
  have low : ∀ y, S y → y ≤ s-x⁻¹ := by
    rintro y ⟨n,rfl⟩
    have u := h _ (show S (((n+1:Nat):R)*x⁻¹) from ⟨n+1,rfl⟩)
    rw [Semiring.natCast_succ] at u
    grind
  have := ls _ low
  have := inv_pos_iff.mpr hx
  grind

theorem powBound {d : R} (hd : 0 < d) (hu : d < 1) (n : Nat) :
    0 < (1-d)^n ∧ (1-d)^n*(1+(n:R)*d) ≤ 1 := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero,Semiring.pow_zero]
    have := zero_lt_one (R:=R)
    grind
  | succ n ih =>
    have hn : 0 ≤ (n:R) := by
      clear ih
      induction n with
      | zero => rw [Semiring.natCast_zero]; grind
      | succ n h => rw [Semiring.natCast_succ]; grind
    have hsq := mul_pos hd hd
    have := mul_nonneg hn (show 0 ≤ d*d by grind)
    have h : (1-d)*(1+((n:R)+1)*d) ≤ 1+(n:R)*d := by grind
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (1-d)^n by grind)
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    exact ⟨mul_pos ih.1 (by grind),by grind⟩

theorem geometric (hc : CompleteUnit R) {d a : R} (hd : 0 < d) (hu : d < 1)
    (ha : 0 < a) (s : Nat → R)
    (err : ∀ n, 0 ≤ a-s n ∧ a-s n ≤ (1-d)^n*a) : Converges s a := by
  intro ε he
  have p := mul_pos he hd
  obtain ⟨N,hN⟩ := arch hc _ (mul_pos ha (inv_pos_iff.mpr p))
  have l := (mul_inv_lt_iff_lt_mul _ _ p).mp hN
  refine ⟨N,?_⟩
  intro n hn
  have cast : (N:R) ≤ (n:R) := by
    induction hn with
    | refl => grind
    | step _ k => rw [Semiring.natCast_succ]; grind
  have c := mul_le_mul_of_nonneg_right cast (show 0 ≤ ε*d by grind)
  obtain ⟨po,bo⟩ := powBound hd hu n
  have k : a < (1+(n:R)*d)*ε := by grind
  have a1 := mul_lt_mul_of_pos_left k po
  have a2 := mul_le_mul_of_nonneg_right bo (show 0 ≤ ε by grind)
  have := err n
  grind

theorem margin (xs : List Nat) (h x : Nat → R)
    (ph : ∀ i ∈ xs, 0 < h i) (px : ∀ i ∈ xs, 0 < x i) :
    ∃ d : R, 0 < d ∧ d < 1 ∧ ∀ i ∈ xs, d*x i < h i := by
  induction xs with
  | nil =>
    obtain ⟨d,hd,h1,_⟩ := smaller (zero_lt_one (R:=R)) zero_lt_one
    exact ⟨d,hd,h1,by simp⟩
  | cons i xs ih =>
    obtain ⟨d,hd,h1,hx⟩ := ih (fun j m => ph j (List.mem_cons.mpr (.inr m)))
      (fun j m => px j (List.mem_cons.mpr (.inr m)))
    have p := px i (by simp)
    obtain ⟨e,he,el,er⟩ := smaller hd (mul_pos (ph i (by simp)) (inv_pos_iff.mpr p))
    refine ⟨e,he,by grind,?_⟩
    intro j m
    rcases List.mem_cons.mp m with e|m
    · subst j; exact (lt_mul_inv_iff_mul_lt _ _ p).mp er
    have := hx j m
    have := mul_lt_mul_of_pos_right el (px j (List.mem_cons.mpr (.inr m)))
    grind

theorem totalLE (f g : Nat → R) (h : ∀ j ∈ xs, f j ≤ g j) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    have := h i (by simp)
    have := ih (fun j m => h _ (List.mem_cons.mpr (.inr m)))
    rw [total,total]; grind

/-- A pointwise geometric tail estimate. K need not be irreducible.
    The same contraction factor applies to every listed state. -/
theorem tailBound {K : Matrix R} {h : Nat → R} (st : Stopped xs K)
    (ph : ∀ i ∈ xs, 0 < h i) (px : ∀ i ∈ xs, 0 < x i)
    (fixed : ∀ i ∈ xs, x i = h i + act xs K x i) :
    ∃ d : R, 0 < d ∧ d < 1 ∧ ∀ n, ∀ i ∈ xs,
      0 ≤ x i - truncated xs K h n i ∧
      x i - truncated xs K h n i ≤ (1-d)^n*x i := by
  obtain ⟨d,hd,h1,ui⟩ := margin xs h x ph px
  refine ⟨d,hd,h1,?_⟩
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [truncated,Semiring.pow_zero]
    have := px _ hi
    grind
  | succ n ih =>
    intro i hi
    let y := truncated xs K h n
    let err := fun j => x j-1*y j
    have e : x i - truncated xs K h (n+1) i = act xs K err i := by
      have q := actLin xs K x y 1 i
      have := fixed _ hi
      change x i - (h i + act xs K y i) = _
      unfold err; rw [q]; grind
    rw [e,Semiring.pow_succ]
    constructor
    · apply nonneg
      intro j hj
      have t : 0 ≤ x j-y j := (ih _ hj).1
      exact mul_nonneg (by unfold err; grind) (st.1 i hi j hj)
    · have b : act xs K err i ≤ (1-d)^n * act xs K x i := by
        unfold act
        rw [←scale]
        apply totalLE
        intro j hj
        have k : x j-y j ≤ (1-d)^n*x j := (ih _ hj).2
        have q := mul_le_mul_of_nonneg_right k (st.1 i hi j hj)
        unfold err; grind
      have s := fixed i hi
      have := ui i hi
      have k : act xs K x i ≤ (1-d)*x i := by grind
      have r := (powBound hd h1 n).1
      have t := mul_le_mul_of_nonneg_left k (show 0 ≤ (1-d)^n by grind)
      grind

theorem expectation (hc : CompleteUnit R) {K : Matrix R} {h p : Nat → R}
    (st : Stopped xs K) (ph : ∀ i ∈ xs, 0 < h i) (px : ∀ i ∈ xs, 0 < x i)
    (fixed : ∀ i ∈ xs, x i = h i + act xs K x i)
    (norm : avg xs p (fun _ => 1) = 1) (pn : ∀ i ∈ xs, 0 ≤ p i) :
    (∀ i ∈ xs, Converges (fun n => truncated xs K h n i) (x i)) ∧
      Converges (fun n => avg xs p (truncated xs K h n)) (avg xs p x) := by
  obtain ⟨d,hd,h1,tail⟩ := tailBound st ph px fixed
  constructor
  · exact fun i hi => geometric hc hd h1 (px i hi) _ (fun n => tail n i hi)
  apply geometric hc hd h1 (avgPos _ _ norm pn px)
  intro n
  let y := truncated xs K h n
  let err := fun j => x j - 1*y j
  have e : avg xs p x - avg xs p y = avg xs p err := by
    unfold err; rw [avgLin]; grind
  change 0 ≤ avg xs p x - avg xs p y ∧ avg xs p x - avg xs p y ≤ _
  rw [e]
  constructor
  · apply nonneg
    intro j hj
    have t : 0 ≤ x j-y j := (tail n j hj).1
    exact mul_nonneg (pn _ hj) (by unfold err; grind)
  · unfold avg
    rw [←scale]
    apply totalLE
    intro j hj
    have k : x j-y j ≤ (1-d)^n*x j := (tail n j hj).2
    have := mul_le_mul_of_nonneg_left k (pn _ hj)
    unfold err; grind
#print axioms expectation
end Transient
