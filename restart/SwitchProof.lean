import SwitchMinor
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

theorem Generator.degreeAt (v : Generator xs A) (xp : 0<x) (j : Nat) :
    (j≤xs.length → 0<(characteristic xs A).d j x) ∧
    (xs.length<j → (characteristic xs A).d j x=0) := by
  induction j generalizing xs with
  | zero => exact ⟨fun _ => v.pos xp,by omega⟩
  | succ j ih =>
    rw [minorSum v.nd]
    constructor
    · intro l
      have y (i : Nat) (hi : i∈xs) : 0<(characteristic (xs.erase i) A).d j x :=
        (ih (v.erase hi)).1 (by rw [List.length_erase_of_mem hi]; omega)
      cases xs with
      | nil => simp at l
      | cons i xs =>
        rw [total]
        have p := y i (by simp)
        have q := Transient.nonneg xs (fun k => (characteristic ((i::xs).erase k) A).d j x)
          (fun k hk => le_of_lt (y k (by simp [hk])))
        grind
    · intro l
      apply vanish
      intro i hi
      have lu := (List.perm_cons_erase hi).length_eq
      rw [List.length_cons] at lu
      exact (ih (v.erase hi)).2 (by rw [List.length_erase_of_mem hi]; omega)

theorem Generator.size (v : Generator xs A) (xp : 0<x) : Size (characteristic xs A) xs.length x :=
  ⟨fun i => (v.degreeAt xp i).1,fun i => (v.degreeAt xp i).2⟩

theorem byMinors (nd : xs.Nodup)
    (h : ∀ i∈xs, Interlace (characteristic (xs.erase i) A) (characteristic xs A) x) :
    Curvature (characteristic xs A) x := by
  intro j
  let p := characteristic xs A
  let q := fun i => characteristic (xs.erase i) A
  have u := Transient.totalLE (xs:=xs)
    (fun i => p.d j x*(q i).d (j+1) x) (fun i => p.d (j+1) x*(q i).d j x)
    (by intro i hi; have := h i hi j; unfold p q; grind)
  rw [FirstStep.scale,FirstStep.scale] at u
  unfold p q at u
  rw [←minorSum nd,←minorSum nd] at u
  grind

structure Family (xs : List Nat) (A : Matrix R) (x : R) : Prop where
  curvature : Curvature (characteristic xs A) x
  columns : ∀ i∈xs, ∀ w : Nat → R, (∀ j∈xs, 0≤w j) →
    Below (characteristic xs A) xs.length x (co xs A w i)

namespace Family

theorem extend (v : Generator xs A) (xp : 0<x) (hi : i∈xs)
    (h : Family (xs.erase i) A x) :
    Interlace (characteristic (xs.erase i) A) (characteristic xs A) x ∧
    ∀ w : Nat → R, (∀ j∈xs, 0≤w j) →
      Below (characteristic xs A) xs.length x (co xs A w i) := by
  let ys := xs.erase i
  have e : xs.Perm (i::ys) := List.perm_cons_erase hi
  have eq : xs.length=ys.length+1 := e.length_eq
  have nd := e.nodup_iff.mp v.nd
  have no := (List.nodup_cons.mp nd).1
  have tail := (v.erase hi).size xp
  have big := v.size xp
  rw [eq] at big
  have sub (j : Nat) (hj : j∈ys) : j∈xs := List.erase_subset hj
  have neg (j : Nat) (hj : j∈ys) : 0 ≤ -A i j := by
    have := v.off i hi j (sub _ hj) (by grind)
    grind
  have combo (w : Nat → R) (wp : ∀ j∈ys, 0≤w j) :
      Below (characteristic ys A) ys.length x
        (fun y => total ys (fun j => (-A i j)*co ys A w j y)) :=
    Below.sum ys (fun j y => (-A i j)*co ys A w j y)
      (fun j hj => (h.columns _ hj w wp).times (neg _ hj))
  have link : Interlace (characteristic ys A) (characteristic xs A) x := by
    have z := combo (fun j => -A j i) (by
      intro j hj
      have := v.off j (sub _ hj) i hi (by grind)
      grind)
    apply minorStep (a:=A i i) _ z h.curvature
    intro y
    rw [charPerm v.nd e]
    exact headChar nd A y
  refine ⟨link,?_⟩
  intro w wp
  have z := combo w (fun j hj => wp _ (sub _ hj))
  have low := (tail.self.times (wp i hi)).add z
  have c := low.trans tail big link
  have k : co xs A w i = fun y =>
      w i*(characteristic ys A).val y + total ys (fun j => (-A i j)*co ys A w j y) := by
    funext y
    unfold co
    rw [valuePerm v.nd e]
    exact headCo nd A w y
  rw [k,eq]; exact c
end Family

theorem Generator.family (v : Generator xs A) (xp : 0<x) : Family xs A x := by
  suffices h : ∀ n, ∀ ys : List Nat, Generator ys A → ys.length≤n → Family ys A x from
    h xs.length xs v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro ys u len
    have eq : ys=[] := by cases ys <;> simp_all
    subst ys
    exact ⟨byMinors u.nd (by simp),by simp⟩
  | succ n ih =>
    intro ys u len
    have j (i : Nat) (hi : i∈ys) := Family.extend u xp hi
      (ih (ys.erase i) (u.erase hi) (by rw [List.length_erase_of_mem hi]; omega))
    exact ⟨byMinors u.nd (fun i hi => (j i hi).1),fun i hi => (j i hi).2⟩

#print axioms Generator.family
end Switch
