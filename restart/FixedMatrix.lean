import FixedBound
import FiniteChain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}

def states (d : Nat) := List.range' 0 (d+1)
def tail (d : Nat) := List.range' 1 d

theorem split (d : Nat) : states d = 0 :: tail d := by
  rw [states,List.range'_succ]; rfl
theorem nd (d : Nat) : (states d).Nodup := List.nodup_range' 1
theorem size (d : Nat) : (states d).length=d+1 := List.length_range'
theorem belongs {i : Nat} : i ∈ states d ↔ i ≤ d := by
  simp only [states,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,_,_⟩; omega
  · intro h; exact ⟨i,by omega,by omega⟩
theorem other {i : Nat} : i ∈ tail d ↔ 0 < i ∧ i ≤ d := by
  simp only [tail,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,_,_⟩; omega
  · intro h; exact ⟨i-1,by omega,by omega⟩

theorem constTotal (xs : List Nat) (v : R) : total xs (fun _ => v) = (xs.length:R)*v := by
  induction xs with
  | nil => simp only [total,List.length_nil,Semiring.natCast_zero]; grind
  | cons j xs ih => rw [total,ih,List.length_cons,Semiring.natCast_succ]; grind

theorem minus (xs : List Nat) (f g : Nat → R) :
    total xs (fun i => f i-g i) = total xs f-total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons j xs ih => rw [total,ih,total,total]; grind

theorem boxTotal (xs : List Nat) (v : Nat → R) (k : ∀ j ∈ xs, -B ≤ v j ∧ v j ≤ B) :
    -((xs.length:R)*B) ≤ total xs v ∧ total xs v ≤ (xs.length:R)*B := by
  have u := Transient.totalLE (xs:=xs) (fun _ => -B) v (fun i hi => (k i hi).1)
  have w := Transient.totalLE (xs:=xs) v (fun _ => B) (fun i hi => (k i hi).2)
  rw [constTotal] at u w
  grind

def pick (R : Type) [Field R] (i j : Nat) : R := if i=j then 1 else 0

theorem extractOne {i : Nat} (p : i ≤ d) (v : Nat → R) :
    total (states d) (fun j => v j * pick R i j) = v i := by
  rw [single _ (nd d) i (belongs.mpr p) _ (by
    intro j hj ne; rw [pick,if_neg (Ne.symm ne)]; grind),pick,if_pos rfl]; grind

def center (R : Type) [Field R] (d : Nat) : R := ((d:R)+1)⁻¹

theorem cen (d : Nat) :
    0 < center R d ∧ center R d ≤ 1 ∧ ((d:R)+1)*center R d=1 := by
  have l := natpos (R:=R) d
  have h : 0 < (d:R)+1 := by grind
  have k := Field.mul_inv_cancel (show (d:R)+1 ≠ 0 by grind)
  unfold center
  exact ⟨inv_pos_iff.mpr h,(mul_le_mul_iff_of_pos_left h).mp (by grind),k⟩

def row (R : Type) [Field R] (d i j : Nat) : R :=
  if i=1 then center R d else pick R (i-1) j-center R d

def J (R : Type) [Field R] (d i j : Nat) : R :=
  if i=0 then -total (tail d) (fun k => row R d k j) else row R d i j

def H (d : Nat) (δ : R) : Mat R :=
  fun i j _ => 2*pick R i j-center R d-δ*J R d i j

structure Safe (d : Nat) (δ : R) : Prop where
  pos : 0 < δ
  tiny : δ*((d:R)+1)<center R d

theorem safeExists (d : Nat) : ∃ δ : R, Safe d δ := by
  have c := cen (R:=R) d
  obtain ⟨δ,p,u,_⟩ := smaller (mul_pos c.1 (inv_pos_iff.mpr
    (show 0<(d:R)+1 by have := natpos (R:=R) d; grind))) c.1
  exact ⟨δ,p,(lt_mul_inv_iff_mul_lt _ _ (by have := natpos (R:=R) d; grind)).mp u⟩

theorem rowBound (d i j : Nat) : -1 ≤ row R d i j ∧ row R d i j ≤ 1 := by
  have := cen (R:=R) d
  unfold row pick
  split <;> grind

theorem jBound (d i j : Nat) :
    -((d:R)+1) ≤ J R d i j ∧ J R d i j ≤ (d:R)+1 := by
  unfold J
  have := natpos (R:=R) d
  split
  · have b := boxTotal (tail d) (fun k => row R d k j) (B:=1) (fun k _ => rowBound _ _ _)
    rw [tail,List.length_range'] at b
    unfold tail; grind
  · have := rowBound (R:=R) d i j; grind

theorem strict (u : Safe d δ) (t : R) {i j : Nat} (ne : i ≠ j) : H d δ i j t < 0 := by
  have := mul_le_mul_of_nonneg_left (jBound (R:=R) d i j).1 (le_of_lt u.pos)
  have := u.tiny
  rw [H,pick,if_neg ne]
  grind
end Fixed
