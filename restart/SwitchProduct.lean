import SwitchPermutation
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {J : Type}

theorem sumDiff (xs : List J) (f g : J → R → R) (d : ∀ i∈xs, Diff (f i) (g i)) :
    Diff (fun x => total xs (fun i => f i x)) (fun x => total xs (fun i => g i x)) := by
  induction xs with
  | nil => exact Diff.const _
  | cons a xs ih => exact (d a (by simp)).add (ih (fun i h => d _ (by simp [h])))

theorem sumExpr (xs : List J) (f : J → R → R) (d : ∀ i∈xs, Expr (f i)) :
    Expr (fun x => total xs (fun i => f i x)) := by
  induction xs with
  | nil => exact Expr.const _
  | cons a xs ih => exact (d a (by simp)).add (ih (fun i h => d _ (by simp [h])))

def basis (R : Type) [Field R] (i j : Nat) : R := if i=j then 1 else 0

def mon (A : Matrix R) (xs : List Nat) (m : Term R) (x : R) :=
  piece (fixed (Transient.shift A x)) m xs 0 0

def part (A : Matrix R) (xs : List Nat) (m : Term R) (i : Nat) (x : R) :=
  piece (fixed (put (Transient.shift A x) (basis R i) i)) m xs 0 0

theorem monStep (A : Matrix R) (m : Term R) (i : Nat) (x : R) :
    mon A (i::xs) m x=(A (m.1 i) i+x*basis R (m.1 i) i)*mon A xs m x := by
  simp only [mon,piece,prod,entries,fixed,Transient.shift,basis]; grind

theorem monExpr (A : Matrix R) (m : Term R) (xs : List Nat) : Expr (mon A xs m) := by
  induction xs with
  | nil => exact Expr.const 1
  | cons i xs ih =>
    rw [funext (monStep (xs:=xs) A m i)]
    exact ((Expr.const _).add (Expr.id.mul (Expr.const _))).mul ih

theorem monDiff (A : Matrix R) (m : Term R) (nd : xs.Nodup) :
    Diff (mon A xs m) (fun x => total xs (fun i => part A xs m i x)) := by
  induction xs with
  | nil => exact Diff.const 1
  | cons i xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [funext (monStep (xs:=xs) A m i)]
    apply ((((Diff.const (A (m.1 i) i)).add (Diff.id.mul (Diff.const (basis R (m.1 i) i))))).mul
      (ih nd)).eq
    intro x
    let c := A (m.1 i) i+x*basis R (m.1 i) i
    have v : part A (i::xs) m i x=basis R (m.1 i) i*mon A xs m x := by
      have k : part A xs m i x = mon A xs m x := by
        apply prodAgree
        intro j hj
        have ne : j≠i := by grind
        simp [entries,fixed,put,ne]
      change entries _ _ i 0 0*part A xs m i x=_
      rw [k]
      simp only [entries,fixed,put,if_true,basis]
      by_cases e : m.1 i=i
      · rw [e]; grind
      simp only [if_neg e,if_neg (Ne.symm e)]; grind
    have u : total xs (fun j => part A (i::xs) m j x)=c*total xs (fun j => part A xs m j x) := by
      rw [←FirstStep.scale]
      apply congrTotal
      intro j hj
      have ne : i≠j := by grind
      simp only [part,piece,prod,entries,fixed,put,if_neg ne,Transient.shift,c,basis]
      grind
    rw [total,v,u]
    unfold c; grind

theorem allDiff (A : Matrix R) (nd : xs.Nodup) :
    Diff (fun x => value xs (Transient.shift A x))
      (fun x => total xs (fun i => value xs (put (Transient.shift A x) (basis R i) i))) := by
  have v := sumDiff (terms R xs) (fun m x => m.2 * mon A xs m x)
    (fun m x => m.2*total xs (fun i => part A xs m i x))
    (by
      intro m _
      apply ((Diff.const m.2).mul (monDiff A m nd)).eq
      intro; grind)
  have h : (fun x => value xs (Transient.shift A x))=
      (fun x => total (terms R xs) (fun m => m.2*mon A xs m x)) := by
    funext x; exact blendTotal _ _ _ _ _
  rw [h]
  apply v.eq
  intro x
  have e : total (terms R xs) (fun m => m.2*total xs (fun i => part A xs m i x)) =
      total (terms R xs) (fun m => total xs (fun i => m.2*part A xs m i x)) := by
    apply congrTotal
    intro m _
    exact (FirstStep.scale _ _ _).symm
  rw [e,exchange]
  apply congrTotal
  intro i _
  exact (blendTotal (fun t : Term R => fun _ => t.2) (fun t => piece (fixed (put (Transient.shift A x) (basis R i) i)) t xs) (terms R xs) 0 0).symm

#print axioms allDiff
end Switch
