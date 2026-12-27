import SwitchLine
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}


def generator (as : List R) (t : R) : Matrix R :=
  fun i j => t*mat as t i j

structure ReversiblePath (N : Nat) (Z : Matrix R) : Prop where
  graph : ∀ i, i<N → ∀ j, j<N → i≠j →
    (Z i j<0 ↔ i+1=j ∨ j+1=i) ∧ (Z i j=0 ↔ i+1≠j ∧ j+1≠i)
  kill : ∀ i, i<N → (0<act (ks N) Z (fun _ => 1) i ↔ i=0) ∧
      (act (ks N) Z (fun _ => 1) i=0 ↔ i≠0)
  balance : ∃ π : Nat → R, (∀ i, i<N → 0<π i) ∧
    ∀ i, i<N → ∀ j, j<N → π i*Z i j=π j*Z j i

def stationary (as : List R) (t : R) (i : Nat) :=
  (t*t)^i * (speed as i)⁻¹

theorem nextBalance (v : Pos as) (t : R) (m : i+1<as.length) :
    stationary as t i*generator as t i (i+1) =
    stationary as t (i+1)*generator as t (i+1) i := by
  have l := Nat.lt_of_succ_lt m
  unfold stationary generator
  rw [lineOff l (by omega),if_neg (by omega),if_pos (by omega),lineOff m (by omega),
    if_pos rfl,if_neg (by omega),Semiring.pow_succ]
  have := congrArg (·*((t*t)^i*t*t*t)) (invId (speedPos v l))
  have := congrArg (·*((t*t)^i*t*t*t)) (invId (speedPos v m))
  grind

theorem edges (v : Biased as t) (l : i<as.length) (m : n<as.length) (h : i≠n) :
    (generator as t i n<0 ↔ i+1=n ∨ n+1=i) ∧
    (generator as t i n=0 ↔ i+1≠n ∧ n+1≠i) := by
  have p := speedPos v.v l
  have q := v.l
  have := mul_pos q p
  have := mul_pos q (mul_pos p (mul_pos q q))
  unfold generator; rw [lineOff l h]
  split <;> split <;> grind

theorem detailed (v : Biased as t) : ReversiblePath as.length (generator as t) := by
  refine ⟨fun _ h _ m e => edges v h m e,?_,stationary as t,?_,?_⟩
  · intro i l
    have e : act (ks as.length) (generator as t) (fun _ => 1) i=
        t*act (ks as.length) (mat as t) (fun _ => 1) i := by
      unfold act generator
      rw [←FirstStep.scale]; apply congrTotal; intros; grind
    rw [lineSum l] at e
    have := mul_pos v.l (speedPos v.v l)
    split at e <;> grind
  · intro i l
    have p : 0<(t*t)^i := by
      clear l
      induction i with
      | zero => rw [Semiring.pow_zero]; grind
      | succ i ih => rw [Semiring.pow_succ]; exact mul_pos ih (mul_pos v.l v.l)
    exact mul_pos p (inv_pos_iff.mpr (speedPos v.v l))
  intro i l j m
  by_cases eq : i=j
  · subst j; rfl
  by_cases x : i+1=j
  · subst j; exact nextBalance v.v t m
  by_cases y : j+1=i
  · subst i; exact (nextBalance v.v t l).symm
  rw [((edges v l m eq).2.mpr ⟨x,y⟩),((edges v m l (Ne.symm eq)).2.mpr ⟨y,x⟩)]
  grind

#print axioms detailed
end Path
end Switch.Design
