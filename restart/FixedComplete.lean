import FixedBound
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}

structure Halves (b : Nat → R) : Prop where
  pos : ∀ n, 0 < b n
  half : ∀ n, 2*b (n+1) = b n

variable {b : Nat → R}

theorem Halves.le (h : Halves b) (n : Nat) : b n ≤ b 0 := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => have := h.half n; have := h.pos n; grind

def halves (u : R) (n : Nat) := (1-(2:R)⁻¹)^n*u

theorem halvesOk (p : 0 < B) : Halves (halves B) := by
  have := Field.mul_inv_cancel (show (2:R) ≠ 0 by grind)
  constructor
  · intro n
    exact mul_pos (Transient.powBound (d:=(2:R)⁻¹) (by grind) (by grind) n).1 p
  · intro n
    unfold halves
    rw [Semiring.pow_succ]
    grind

theorem vanishes (hc : CompleteUnit R) (hp : 0 < B) (hp' : 0 < C)
    (h : ∀ n, a ≤ halves B n*C) : a ≤ 0 := by
  by_cases z : 0 < a
  · have := Field.mul_inv_cancel (show (2:R) ≠ 0 by grind)
    let s := fun n => B*C-halves B n*C
    obtain ⟨n,k⟩ := Transient.geometric hc (d:=(2:R)⁻¹) (by grind) (by grind)
      (mul_pos hp hp') s (by
        intro n
        have := mul_pos ((halvesOk hp).pos n) hp'
        unfold s halves at *
        grind) _ z
    have := (k n (by omega)).2
    have := h n
    unfold s at *
    grind
  grind

theorem scalar (hc : CompleteUnit R) (h : Halves b) (s : Nat → R)
    (l : ∀ n, -b n ≤ s (n+1)-s n ∧ s (n+1)-s n ≤ b n) :
    ∃ v, ∀ n, -(2*b n) ≤ v-s n ∧ v-s n ≤ 2*b n := by
  let u := fun n => s n-2*b n
  let v := fun n => s n+2*b n
  have nest {i j : Nat} (k : i ≤ j) : u i ≤ u j ∧ v j ≤ v i := by
    induction k with
    | refl => exact ⟨le_refl _,le_refl _⟩
    | @step j hj ih =>
      have := l j
      have := h.half j
      unfold u v at *
      grind
  have sep (i j : Nat) : u i ≤ v j := by
    by_cases c : i ≤ j
    · have := (nest c).1
      have := h.pos j
      unfold u v at *
      grind
    have := (nest (show j ≤ i by omega)).2
    have := h.pos i
    unfold u v at *
    grind
  let D := v 0-u 0
  have dp : 0 < D := by have := h.pos 0; unfold D u v; grind
  let T := fun x => (x-u 0)/D
  have tt (x : R) : T x * D = x-u 0 := denom dp
  let S := fun x => ∃ n, x=T (u n)
  obtain ⟨t,ut,lo⟩ := hc S (by
    refine ⟨0,?_⟩
    have := tt (u 0)
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right dp).mp <;> grind)
    (by
      rintro x ⟨n,rfl⟩
      have := tt (u n)
      have := (nest (Nat.zero_le n)).1
      have := sep n 0
      constructor <;> apply (mul_le_mul_iff_of_pos_right dp).mp <;> unfold D at * <;> grind)
  refine ⟨u 0+t*D,?_⟩
  intro n
  have j := mul_le_mul_of_nonneg_right (ut _ ⟨n,rfl⟩) (le_of_lt dp)
  have k := mul_le_mul_of_nonneg_right (lo (T (v n)) (by
    rintro x ⟨m,rfl⟩
    apply (mul_le_mul_iff_of_pos_right dp).mp
    rw [tt,tt]; have := sep m n; grind)) (le_of_lt dp)
  rw [tt] at j k
  unfold u v at *
  grind

def partials (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => partials f n+f n

theorem complete (hc : CompleteUnit R) (h : Halves b) (s : Nat → R → R)
    (l : ∀ n, Bound d (b n) (fun x => s (n+1) x-s n x)) :
    ∃ v : R → R, ∀ n, Bound d (2*b n) (fun x => v x-s n x) := by
  induction d generalizing s with
  | zero =>
    have k (n : Nat) : -b n ≤ s (n+1) 0-s n 0 ∧ s (n+1) 0-s n 0 ≤ b n ∧
        ∀ x, s (n+1) x-s n x = s (n+1) 0-s n 0 := by
      obtain ⟨u,_,_,e⟩ := l n
      dsimp only at e
      have := e 0
      exact ⟨by grind,by grind,fun x => by rw [e x,e 0]⟩
    obtain ⟨v,j⟩ := scalar hc h (fun n => s n 0) (fun n => ⟨(k n).1,(k n).2.1⟩)
    refine ⟨fun x => s 0 x+v-s 0 0,fun n => ⟨_,(j n).1,(j n).2,?_⟩⟩
    intro x
    induction n with
    | zero => grind
    | succ n ih => have := (k n).2.2 x; grind
  | succ d ih =>
    have k (n : Nat) : ∃ f, -b n ≤ s (n+1) 0-s n 0 ∧ s (n+1) 0-s n 0 ≤ b n ∧
        Bound d (b n) f ∧ ∀ x, s (n+1) x-s n x = s (n+1) 0-s n 0+x*f x := by
      obtain ⟨a,f,_,_,hf,e⟩ := l n
      dsimp only at e
      have := e 0
      exact ⟨f,by grind,by grind,hf,fun x => by rw [e x,e 0]; grind⟩
    let f := fun n => Classical.choose (k n)
    have j := fun n => Classical.choose_spec (k n)
    obtain ⟨v,ev⟩ := scalar hc h (fun n => s n 0) (fun n => ⟨(j n).1,(j n).2.1⟩)
    let A := fun n x => partials (fun i => f i x) n
    obtain ⟨q,eq⟩ := ih A (by
      intro n
      have e : (fun x => A (n+1) x-A n x) = f n := by
        funext x; unfold A; rw [partials]; grind
      rw [e]; exact (j n).2.2.1)
    refine ⟨fun x => s 0 x+v-s 0 0+x*q x,fun n => ⟨_,_,(ev n).1,(ev n).2,eq n,?_⟩⟩
    intro x
    have e : s n x = s 0 x+s n 0-s 0 0+x*A n x := by
      induction n with
      | zero => unfold A; rw [partials]; grind
      | succ n ih =>
        have t : s (n+1) x-s n x = s (n+1) 0-s n 0+x*f n x := (j n).2.2.2 x
        unfold A at *
        rw [partials]
        grind
    grind

#print axioms complete
end Fixed
