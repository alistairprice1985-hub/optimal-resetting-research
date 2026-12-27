import SwitchBMSpacing
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}


private theorem squares (h : 0≤a) (m : a≤b) : a*a≤b*b := by
  have := mul_nonneg (show 0≤b-a by grind) (show 0≤b+a by grind); grind

theorem expLower (e : Exponential E) : 1≤4*E (-1) := by
  let t := (4:R)⁻¹
  have j : 4*t=1 := by
    have := Field.inv_mul_cancel (a:=(4:R)) (by grind)
    unfold t; grind
  have l := e.lower (-t)
  have a := squares (show (0:R)≤3 by grind) (show 3≤4*E (-t) by grind)
  have b := squares (show (0:R)≤9 by grind) (show 9≤16*E (-t)*E (-t) by grind)
  have g := e.add (-t) (-t)
  have k := e.add (-t+ -t) (-t+ -t)
  rw [show -t+ -t+(-t+ -t)= -1 by grind] at k; rw [k,g]; grind

theorem smallDecay (e : Exponential E) (l : 0<a) (u : a≤2) :
    1-E (-a)≤16*a*E (-a) := by
  have k := squares (show (0:R)≤1 by grind) (expLower e)
  have m := e.add (-1) (-1)
  have n := e.mono (show (-1:R)+ -1≤ -a by grind)
  have v := mul_le_mul_of_nonneg_left (show 1≤16*E (-a) by grind) (le_of_lt l)
  have := e.lower (-a); grind

theorem largeDecay (e : Exponential E) (l : 75≤b) : 64*(b*b*b)*E (-b)≤1 ∧ 64*E (-b)≤1 := by
  let x := b/8
  have k : x*8=b := denom (by grind)
  have p : 0<x := by grind
  have bp : 0<b := by grind
  have f := e.inverse x
  have h := mul_le_mul_of_nonneg_right (e.lower x) (le_of_lt (e.pos (-x)))
  have u : b*E (-x)≤8 := by
    have := e.pos (-x); have := congrArg (fun y => y*E (-x)) k; grind
  have d := squares (le_of_lt (mul_pos bp (e.pos _))) u
  have w := squares (le_of_lt (mul_pos (mul_pos bp (e.pos _)) (mul_pos bp (e.pos _)))) d
  have r := squares (mul_nonneg (by
      have t := mul_pos bp (e.pos (-x))
      exact le_of_lt (mul_pos t t)) (by
      have t := mul_pos bp (e.pos (-x))
      exact le_of_lt (mul_pos t t))) w
  have u0 := e.add (-x) (-x)
  have u1 := e.add (-x+ -x) (-x+ -x)
  let t := -x+ -x+(-x+ -x)
  have u2 := e.add t t
  rw [show t+t= -b by unfold t; grind] at u2
  have z : b*b*b*b*b*b*b*b*E (-b)≤16777216 := by
    unfold t at u2; rw [u2,u1,u0]; grind
  have v := squares (show (0:R)≤75 by grind) l
  have g := squares (show (0:R)≤75*75 by grind) v
  have m := mul_le_mul_of_nonneg_right g (le_of_lt bp)
  have n := mul_pos (mul_pos bp bp) bp
  have j := mul_le_mul_of_nonneg_right (show 1073741824≤b*b*b*b*b by grind) (le_of_lt (mul_pos n (e.pos (-b))))
  have := mul_le_mul_of_nonneg_right v (le_of_lt bp)
  have := mul_le_mul_of_nonneg_right (show 1≤b*b*b by grind) (le_of_lt (e.pos (-b)))
  constructor <;> grind

#print axioms largeDecay
end Switch.BM
