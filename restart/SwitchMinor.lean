import SwitchArrays
import SwitchExpand
import SwitchProduct
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {A : Matrix R}
theorem coBasis (nd : xs.Nodup) (hi : i ∈ xs) (A : Matrix R) (x : R) :
    co xs A (basis R i) i x=char (xs.erase i) A x := by
  have h := List.perm_cons_erase hi
  have q := h.nodup_iff.mp nd
  obtain ⟨no,ny⟩ := List.nodup_cons.mp q
  unfold co
  rw [valuePerm nd h]
  change co (i::xs.erase i) A (basis R i) i x = _
  rw [headCo q,vanish _ _ (by
    intro j hj
    have e : co (xs.erase i) A (basis R i) j x=0 := by
      have t := putScale ny hj (Transient.shift A x) (fun _ => 0) 0
      unfold co
      rw [← show value (xs.erase i)
        (put (Transient.shift A x) (fun (_ : Nat) => 0*0) j)=0 by grind]
      apply valueEq ny
      intro k hk l hl
      have ne : i≠k := by grind
      simp [put,basis,ne]
      grind
    rw [e]; grind)]
  simp only [basis,if_true]; grind

def characteristic (xs : List Nat) (A : Matrix R) : P R :=
  ⟨char xs A,by
    have e : char xs A = fun x => total (terms R xs) (fun m => m.2*mon A xs m x) := by
      funext x; exact blendTotal _ _ _ _ _
    rw [e]
    exact sumExpr _ (fun m x => m.2*mon A xs m x)
      (fun m _ => (Expr.const _).mul (monExpr A m xs))⟩

theorem charPerm (nd : xs.Nodup) (w : xs.Perm ys) (A : Matrix R) :
    characteristic xs A = characteristic ys A := by
  have h : char xs A=char ys A := funext (fun _ => valuePerm nd w _)
  unfold characteristic
  congr

theorem minorSum (nd : xs.Nodup) (A : Matrix R) (n : Nat) (x : R) :
    (characteristic xs A).d (n+1) x =
      total xs (fun j => (characteristic (xs.erase j) A).d n x) := by
  have e : ∀ y, (characteristic xs A).der.val y=
      total xs (fun j => (characteristic (xs.erase j) A).val y) := by
    intro y
    have k := (characteristic xs A).diff.unique (allDiff A nd) y
    rw [k]; apply congrTotal
    intro j hj; exact coBasis nd hj A y
  have j := (characteristic xs A).der.totalD xs (fun j => characteristic (xs.erase j) A) e n x
  unfold P.d at j ⊢
  rw [P.jetDer] at j; exact j

structure Generator (xs : List Nat) (A : Matrix R) : Prop where
  nd : xs.Nodup
  off : Off xs A
  row : Row xs A

namespace Generator
variable (h : Generator xs A)
include h

theorem perm (w : xs.Perm ys) : Generator ys A := by
  refine ⟨w.nodup_iff.mp h.nd,fun i hi j hj => h.off i (w.symm.subset hi) j (w.symm.subset hj),?_⟩
  intro i hi
  unfold act
  rw [←FirstStep.perm w]
  exact h.row i (w.symm.subset hi)

theorem erase (hi : i ∈ xs) : Generator (xs.erase i) A := by
  have a := h.perm (List.perm_cons_erase hi)
  refine ⟨List.Nodup.erase _ h.nd,
    fun j hj k hk => h.off j (List.erase_subset hj) k (List.erase_subset hk),?_⟩
  intro j hj
  have ne : j ≠ i := by have := (List.nodup_cons.mp a.nd).1; grind
  have v := a.row j (by simp [hj])
  have b := h.off j (List.erase_subset hj) i hi ne
  unfold act at *
  rw [total] at v; grind

theorem pos (xp : 0<x) : 0 < (characteristic xs A).val x := by
  apply valuePos h.nd
  refine ⟨?_,fun _ => 1,?_⟩
  · intro i hi j hj ne
    have := h.off i hi j hj ne
    simp only [Transient.shift,if_neg ne]; grind
  intro i hi
  rw [actShift h.nd _ _ _ _ hi]
  have := h.row i hi; grind
end Generator
#print axioms minorSum
end Switch
