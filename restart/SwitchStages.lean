import SwitchUniform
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


def ks : Nat → List Nat
 | 0 => []
 | n+1 => 0::(ks n).map Nat.succ

theorem mem : i∈ks n ↔ i<n := by
  induction n generalizing i with
  | zero => simp [ks]
  | succ n ih =>
    rw [ks,List.mem_cons,List.mem_map]
    simp only [ih]
    constructor
    · rintro (rfl|⟨j,l,rfl⟩) <;> omega
    intro l
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i,by omega,rfl⟩

theorem length (n : Nat) : (ks n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ks,ih]

theorem distinct (n : Nat) : (ks n).Nodup := by
  induction n with
  | zero => simp [ks]
  | succ n ih =>
    rw [ks,List.nodup_cons]
    exact ⟨by simp,ih.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e))⟩

def push (x : R) (p : Nat → R) : Nat → R
 | 0 => x
 | n+1 => p n

theorem totalMap (is : List Nat) (f : Nat → R) :
    total (is.map Nat.succ) f=total is (fun i => f (i+1)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,total,ih]

theorem tot (n : Nat) (p : Nat → R) :
    total (ks (n+1)) p=p 0+total (ks n) (fun i => p (i+1)) := by
  rw [ks,total,totalMap]

def combine (as : List R) (p : Nat → R) (f : List R → R) :=
  total (ks as.length) (fun i => p i*f (as.drop (i+1)))

theorem combineStep (p : Nat → R) (a : R) (as : List R) (f : List R → R) :
    combine (a::as) p f=p 0*f as+combine as (fun i => p (i+1)) f := by
  unfold combine; rw [List.length_cons,tot]; rfl

theorem combineAdd (as : List R) (p q : Nat → R) (f : List R → R) :
    combine as (fun i => p i+q i) f=combine as p f+combine as q f := by
  unfold combine; rw [←plus]; apply congrTotal; intros; grind

theorem combineScale (as : List R) (x : R) (p : Nat → R) (f : List R → R) :
    combine as (fun i => x*p i) f=x*combine as p f := by
  unfold combine; rw [←FirstStep.scale]; apply congrTotal; intros; grind

def Q (t r : R) : List R → R
 | [] => 0
 | a::as => (1+a⁻¹*r)*Q t r as+a⁻¹+t*t*(Q t r as-Q t r as.tail)
termination_by as => as.length
decreasing_by all_goals simp <;> omega

def P (t r : R) (as : List R) := 1+r*Q t r as

def prod (as : List R) (r : R) : R :=
  match as with
  | [] => 1
  | a::bs => (1+a⁻¹*r)*prod bs r

def full (κ : R) (as : List R) := as++[κ]
def Pos (as : List R) := ∀ x∈as, 0<x
def Faster (κ : R) (as : List R) := ∀ x∈as, κ<x

theorem Faster.positive (v : Faster κ as) (l : 0<κ) : Pos as :=
  fun _ m => lt_trans l (v _ m)

theorem Pos.fullList (v : Pos as) (l : 0<κ) : Pos (full κ as) := by
  intro x m; simp [full] at m
  rcases m with m|rfl
  · exact v x m
  exact l

theorem invId (p : 0<a) : a⁻¹*a=1 := by
  have := denom (x:=(1:R)) p
  simp only [Field.div_eq_mul_inv] at this; grind

theorem prodPos (v : Pos as) (l : 0≤r) : 0<prod as r := by
  induction as with
  | nil => exact zero_lt_one
  | cons a as ih =>
    have := mul_nonneg (le_of_lt (inv_pos_iff.mpr (v a (by simp)))) l
    exact mul_pos (by grind) (ih (fun _ m => v _ (by simp [m])))

theorem prodId (as : List R) (r : R) : P 0 r as=prod as r := by
  induction as with
  | nil => rw [P,Q,prod]; grind
  | cons a as ih =>
    rw [P,Q,prod,←ih,P]; grind

theorem fullId (κ : R) (as : List R) (r : R) :
    P 0 r (full κ as)=(1+κ⁻¹*r)*prod as r := by
  rw [prodId]; unfold full
  induction as with
  | nil => simp only [List.nil_append,prod]
  | cons a as ih => rw [List.cons_append,prod,prod,ih]; grind

theorem jumps (t : R) (l : 0≤r) (v : Pos as) :
    0≤Q t r as ∧ Q t r as.tail≤Q t r as ∧ (as≠[] → Q t r as.tail<Q t r as) := by
  induction as with
  | nil => simp [Q]; exact le_refl _
  | cons a as ih =>
    obtain ⟨b,e,_⟩ := ih (fun _ m => v _ (by simp [m]))
    have c := inv_pos_iff.mpr (v a (by simp))
    have := mul_nonneg (mul_nonneg (le_of_lt c) l) b
    have sq : 0≤t*t := by have := sq_nonneg (a:=t); grind
    have := mul_le_mul_of_nonneg_left e sq
    rw [Q,List.tail_cons]; grind

#print axioms jumps
end Path
end Switch.Design
