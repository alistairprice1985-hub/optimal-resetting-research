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

variable {E A : R → R}
def assembly (ys : List (Site R)) (j : Site R) (xs : List (Site R)) := ys++j::xs

structure Slice (j : Site R) (ys xs : List (Site R)) (H τ : R) (T : R → Prop) : Prop where
  head : Level T (steep ys) H τ j xs
  front : ValidList ys
  back : ValidList xs
  left : j.id∉ids ys
  right : j.id∉ids xs
  charge : j.mass ≤ 1
  hn : 0≤H

namespace Slice
variable (u : Slice j ys xs H τ T)
include u

theorem early (rp : 0≤r) (tr : T r) :
    1000000*(sumB ys r+sumB xs r+H) ≤ j.c*r+j.c*j.cut := by
  have := mul_le_mul_of_nonneg_right (u.head.late r rp tr) rp
  have := (bumpSum u.front rp).2.2
  have := (bumpSum u.back rp).2.1
  have := u.head.early
  grind

theorem small (rp : 0≤r) (ru : r≤4*j.a) :
    100000*(sumB ys r+sumB xs r+H) ≤ j.mass := by
  have := u.early rp (u.head.limit _ rp ru)
  have := mul_le_mul_of_nonneg_left ru (le_of_lt u.head.cp)
  have := mul_le_mul_of_nonneg_left u.head.small (le_of_lt u.head.cp)
  have := u.head.mp; unfold Site.mass at *; grind

theorem pen (rp : j.cut<r) (tr : T r) :
    100000*(sumB ys r+sumB xs r+H) ≤ j.c*r := by
  have rl := lt_trans u.head.dp rp
  have := u.early (le_of_lt rl) tr
  have := mul_lt_mul_of_pos_left rp u.head.cp
  have := mul_pos u.head.cp rl
  grind

theorem slopeSmall (rp : 0≤r) (ru : r≤j.cut) : 1000000*bump j r≤j.mass := by
  have := (bumpPenalty u.head.toValid rp).1
  have := mul_le_mul_of_nonneg_left ru (le_of_lt u.head.cp)
  have := mul_le_mul_of_nonneg_left u.head.small (le_of_lt u.head.cp)
  have := u.head.mp; unfold Site.mass at *; grind

theorem delta (v : Cube X) (rp : 0≤r) (l : 0≤A r) (b : A r≤H) :
    0 ≤ A r+wave ys X r+wave xs X r ∧
      A r+wave ys X r+wave xs X r ≤ 5*(sumB ys r+sumB xs r+H) := by
  have := waveBound u.front v rp
  have := waveBound u.back v rp
  have := u.hn; grind

theorem localError (v : Cube X) (rp : 0≤r) (ru : r≤4*j.a)
    (l : 0≤A r) (b : A r≤H) :
    0 ≤ A r+wave ys X r+wave xs X r ∧
    20000*(A r+wave ys X r+wave xs X r) ≤ j.mass := by
  have := u.delta v rp l b
  have := u.small rp ru
  grind

theorem localLip (q : Apart j.id X Y h) (hp : 0≤h) (rp : 0≤r) (ru : r≤4*j.a) :
    let z := wave ys X r+wave xs X r-(wave ys Y r+wave xs Y r);
    -(h*j.mass) ≤ 50000*z ∧ 50000*z≤h*j.mass := by
  have := waveLip u.front rp q u.left
  have := waveLip u.back rp q u.right
  have := mul_le_mul_of_nonneg_left (u.small rp ru) hp
  have := mul_nonneg hp u.hn
  grind
end Slice

theorem splitWave (ys xs : List (Site R)) (j : Site R) (X : Nat → R) (r : R) :
    wave (assembly ys j xs) X r = wave ys X r+(θ X j*bump j r+wave xs X r) := by
  unfold assembly wave
  rw [Permutations.totalAppend,total]

theorem splitMass (ys xs : List (Site R)) (j : Site R) :
    mass (assembly ys j xs) = mass ys+(j.mass+mass xs) := by
  unfold assembly mass
  rw [Permutations.totalAppend,total]

#print axioms Slice.localLip
end Switch.Design
