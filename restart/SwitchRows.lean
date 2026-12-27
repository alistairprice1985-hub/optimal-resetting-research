import SwitchBumps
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

open Transient
abbrev RowFn (R : Type) := (Nat → R) → R
def unit (R : Type) [Field R] (i j : Nat) : R := if j=i then 1 else 0

def Lin (ks : List Nat) (f : RowFn R) :=
  ∀ x : Nat → R, total ks (fun j => x j * f (unit R j))=f x

variable {ks : List Nat} {f g : RowFn R}
theorem Lin.eval (nd : ks.Nodup) (hi : i∈ks) : Lin (R:=R) ks (fun x => x i) := by
  intro x
  rw [single _ nd _ hi _ (by intro j _ ne; dsimp only [unit]; rw [if_neg (Ne.symm ne)]; grind)]
  simp [unit]; grind

theorem Lin.zero : Lin (R:=R) ks (fun _ => 0) := by
  intro x; apply vanish; intros; grind

theorem Lin.add (u : Lin ks f) (v : Lin ks g) : Lin ks (fun x => f x+g x) := by
  intro x
  have e : total ks (fun j => x j * (f (unit R j)+g (unit R j))) =
      total ks (fun j => x j*f (unit R j)+x j*g (unit R j)) := by apply congrTotal; intros; grind
  rw [e,plus,u x,v x]

theorem Lin.scale (c : R) (u : Lin ks f) : Lin ks (fun x => c*f x) := by
  intro x
  dsimp only; rw [←u x,←FirstStep.scale]; apply congrTotal; intros; grind

theorem Lin.sub (u : Lin ks f) (v : Lin ks g) : Lin ks (fun x => f x-g x) := by
  have a := u.add (v.scale (-1))
  rw [show (fun x => f x-g x)=(fun x => f x+(-1)*g x) by funext; grind]
  exact a

theorem Lin.sum (xs : List (Site R)) (m : Site R → RowFn R)
    (h : ∀ i∈xs, Lin ks (m i)) : Lin ks (fun x => total xs (fun j => m j x)) := by
  induction xs with
  | nil => exact zero
  | cons i xs ih => exact (h i (by simp)).add (ih (fun _ l => h _ (by simp [l])))

def left (j : Site R) := 2*j.id+2
def right (j : Site R) := 2*j.id+3
def pairs (xs : List (Site R)) := xs.flatMap (fun j => [left j,right j])
def states (z : Bool) (xs : List (Site R)) := 0::((if z then [1] else [])++pairs xs)

theorem stateCount (z : Bool) (xs : List (Site R)) :
    (states z xs).length = 2*xs.length+1+z.toNat := by
  have e : (pairs xs).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change (left i::right i::pairs xs).length=_
      simp only [List.length_cons]; omega
  cases z <;> simp [states,e] <;> omega

theorem pairMem {k : Nat} : k∈pairs xs ↔ ∃ j∈xs, k=left j ∨ k=right j := by
  simp [pairs]

theorem stateMem {k : Nat} : k∈states z xs ↔
    k=0 ∨ (z=true ∧ k=1) ∨ ∃ j∈xs, k=left j ∨ k=right j := by
  cases z <;> simp [states,pairMem]

theorem pairND (u : (ids xs).Nodup) : (pairs xs).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons i xs ih =>
    obtain ⟨no,z⟩ := List.nodup_cons.mp u
    change (left i::right i::pairs xs).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,ih z⟩⟩
    · intro m
      rcases List.mem_cons.mp m with e|e
      · unfold left right at e; omega
      obtain ⟨j,h,b⟩ := pairMem.mp e
      apply no; apply List.mem_map.mpr
      exact ⟨j,h,by unfold left right at b; omega⟩
    intro m
    obtain ⟨j,h,b⟩ := pairMem.mp m
    apply no; apply List.mem_map.mpr
    exact ⟨j,h,by unfold left right at b; omega⟩

theorem stateND (z : Bool) (u : (ids xs).Nodup) : (states z xs).Nodup := by
  have v (k : Nat) (h : k≤1) : k∉pairs xs := by
    intro m
    obtain ⟨_,_,e⟩ := pairMem.mp m
    unfold left right at e; omega
  cases z <;> simp [states,List.nodup_cons,v 0 (by omega),v 1 (by omega),pairND u]

theorem idUnique (u : (ids xs).Nodup) {i j : Site R} (hi : i∈xs) (hj : j∈xs)
    (e : i.id=j.id) : i=j := by
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    obtain ⟨no,z⟩ := List.nodup_cons.mp u
    rcases List.mem_cons.mp hi with rfl|a <;> rcases List.mem_cons.mp hj with rfl|b
    · rfl
    · exact False.elim (no (List.mem_map.mpr ⟨j,b,e.symm⟩))
    · exact False.elim (no (List.mem_map.mpr ⟨i,a,e⟩))
    exact ih z a b

structure Rows (z : Bool) (xs : List (Site R)) where
  hub : RowFn R
  one : RowFn R
  first : Site R → RowFn R
  second : Site R → RowFn R

namespace Rows
variable (m : Rows z xs)

open Classical in
noncomputable def pick (k : Nat) : RowFn R :=
  if k=0 then m.hub else if k=1 then m.one else
  if h : ∃ j∈xs, k=left j ∨ k=right j then
    let j := Classical.choose h
    if k=left j then m.first j else m.second j
  else fun _ => 0

theorem central : m.pick 0=m.hub := by simp [pick]
theorem base : m.pick 1=m.one := by simp [pick]
theorem pair (u : (ids xs).Nodup) (hj : j∈xs) :
    m.pick (left j)=m.first j ∧ m.pick (right j)=m.second j := by
  have w (k : Nat) (e : k=left j ∨ k=right j) :
      m.pick k=if k=left j then m.first j else m.second j := by
    have h : ∃ t∈xs, k=left t ∨ k=right t := ⟨j,hj,e⟩
    have k0 : k≠0 := by unfold left right at e; omega
    have k1 : k≠1 := by unfold left right at e; omega
    have o := Classical.choose_spec h
    have l : Classical.choose h=j := idUnique u o.1 hj
      (by have := o.2; unfold left right at this e; omega)
    unfold pick; rw [if_neg k0,if_neg k1,dif_pos h]; simp only [l]
  rw [w _ (.inl rfl),w _ (.inr rfl),if_pos rfl,if_neg (show right j≠left j by unfold right left; omega)]; simp

noncomputable def matrix : Matrix R := fun i j => m.pick i (unit R j)

theorem actEq {i : Nat} (h : Lin (states z xs) (m.pick i)) (x : Nat → R) :
    act (states z xs) m.matrix x i = m.pick i x := h x
end Rows
#print axioms Rows.pair
end Switch.Design
