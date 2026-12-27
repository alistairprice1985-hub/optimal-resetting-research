import SwitchInverse
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}

inductive Split : R → R → Prop
| nil : Split 0 1
| step {x p a : R} (l : 0≤a) (w : Split x p) : Split (a+x) ((1+a)*p)

theorem Split.singleton (l : 0≤x) : Split x (1+x) := by
  simpa only [Semiring.add_zero,Semiring.mul_one] using Split.step l Split.nil

theorem Split.sign (v : Split x p) : 0≤x ∧ 0<p := by
  induction v with
  | nil => grind
  | step l _ ih => exact ⟨by grind,mul_pos (by grind) ih.2⟩

theorem Split.append (v : Split x p) (w : Split y q) : Split (x+y) (p*q) := by
  induction v with
  | nil => rw [show 0+y=y by grind,Semiring.one_mul]; exact w
  | step l _ ih =>
    simpa only [Semiring.add_assoc,Semiring.mul_assoc] using Split.step l ih

theorem Split.cut (v : Split z p) (l : 0≤x) (u : x≤z) :
    ∃ a b, Split x a ∧ Split (z-x) b ∧ p≤a*b := by
  induction v generalizing x with
  | nil =>
    have e : x=0 := by grind
    subst x
    exact ⟨1,1,.nil,by rw [show (0:R)-0=0 by grind]; exact .nil,by grind⟩
  | @step z p a g w ih =>
    by_cases k : a≤x
    · obtain ⟨b,c,m,n,h⟩ := ih (x:=x-a) (by grind) (by grind)
      have i := Split.step g m
      rw [show a+(x-a)=x by grind] at i
      rw [show a+z-x=z-(x-a) by grind]
      have := mul_le_mul_of_nonneg_left h (show 0≤1+a by grind)
      exact ⟨_,_,i,n,by grind⟩
    have i := Split.step (show 0≤a-x by grind) w
    rw [show a+z-x=a-x+z by grind]
    have := mul_nonneg (mul_nonneg l (show 0≤a-x by grind)) (le_of_lt w.sign.2)
    exact ⟨_,_,.singleton l,i,by grind⟩

theorem Split.tiny (v : Split x p) (u : 2*x≤1) : (1-x)*p≤1 := by
  induction v with
  | nil => grind
  | @step x p a l v ih =>
    have := ih (by grind)
    have := mul_nonneg (mul_nonneg l (show 0≤a+x by have := v.sign; grind)) (le_of_lt v.sign.2)
    grind

theorem powTwo (n : Nat) : (1:R)≤2^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem Split.bounded (n : Nat) (v : Split x p) (l : 2*x≤(n:R)) : p≤2^n := by
  induction n generalizing x p with
  | zero =>
    rw [Semiring.natCast_zero] at l
    have e : x=0 := by have := v.sign; grind
    rw [Semiring.pow_zero]
    subst x; have := v.tiny (by grind); grind
  | succ n ih =>
    rw [Semiring.natCast_succ] at l
    have d : 1/(2:R)*2=1 := denom (by grind)
    have hn : 0≤(n:R) := by
      clear l ih
      induction n with
      | zero => rw [Semiring.natCast_zero]; grind
      | succ n ih => rw [Semiring.natCast_succ]; grind
    have hp : (1:R)≤2^n := powTwo n
    rw [Semiring.pow_succ]
    by_cases h : 2*x≤1
    · have := v.tiny h
      have := mul_le_mul_of_nonneg_right h (le_of_lt v.sign.2)
      grind
    obtain ⟨a,b,i,j,e⟩ := v.cut (x:=1/2) (by grind) (by grind)
    have := i.tiny (by grind)
    have := congrArg (·*a) d
    have al : a≤2 := by grind
    have bl := ih j (by grind)
    have := mul_le_mul_of_nonneg_right al (le_of_lt j.sign.2)
    grind

structure Top (x p : R) : Prop where
  upper : ∀ y, Split x y → y≤p
  least : ∀ z, (∀ y, Split x y → y≤z) → p≤z

theorem supremum (hc : CompleteUnit R) (l : 0≤x) : ∃ p, Top x p := by
  obtain ⟨n,h⟩ := Transient.arch hc (2*x+1) (by grind)
  let K := (2:R)^n
  have e : 1≤K := powTwo n
  have kp : 0<K := by grind
  let P := fun a => a=0 ∨ Split x (a*K)
  have rng : ∀ a, P a → 0≤a ∧ a≤1 := by
    intro a m; rcases m with rfl|w
    · grind
    have := w.sign.2
    have u : a*K≤K := w.bounded n (by grind)
    constructor <;> apply (mul_le_mul_iff_of_pos_right kp).mp <;> grind
  obtain ⟨y,b,t⟩ := hc P (.inl rfl) rng
  refine ⟨y*K,?_,?_⟩
  · intro z m
    have r : z/K*K=z := denom kp
    have := mul_le_mul_of_nonneg_right (b (z/K) (.inr (by rw [r]; exact m))) (le_of_lt kp)
    grind
  intro z m
  have r : z/K*K=z := denom kp
  have u := t (z/K) (by
    intro a h
    apply (mul_le_mul_iff_of_pos_right kp).mp
    rw [r]
    rcases h with rfl|w
    · have := m _ (.singleton l); grind
    exact m _ w)
  have := mul_le_mul_of_nonneg_right u (le_of_lt kp); grind

#print axioms supremum
end Switch.BM
