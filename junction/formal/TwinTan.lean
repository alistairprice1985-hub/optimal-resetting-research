import TwinExp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}
open Moments
variable (e₀ : Switch.BM.Exponential E)
include e₀


theorem ratio (i : 0≤δ) (l : 17≤100*y) (xp : 0<x) (q₀ : x≤y+δ)
    (vp : 0≤v) : tan E (x*v)≤(1+12*δ)*tan E (y*v) := by
  let a := x*v
  let b := y*v
  have bp : 0≤b := mul_nonneg (by grind) vp
  have ap : 0≤a := mul_nonneg (le_of_lt xp) vp
  have a₀ := e₀.pos (2*a)
  have b₀ := e₀.pos (2*b)
  have q : a-b≤6*δ*b := by
    unfold a b
    have := mul_le_mul_of_nonneg_right q₀ vp
    have := mul_le_mul_of_nonneg_right l (mul_nonneg i vp)
    have := mul_nonneg i vp;grind
  have m := mul_le_mul_of_nonneg_left (e₀.lower (2*b-2*a)) (le_of_lt a₀)
  rw [←e₀.add,show 2*a+(2*b-2*a)=2*b by grind] at m
  have n := mul_le_mul_of_nonneg_left q (le_of_lt a₀)
  have h := e₀.lower (2*b)
  have t := mul_le_mul_of_nonneg_left h (mul_nonneg i (le_of_lt a₀))
  have s := mul_le_mul_of_nonneg_left h i
  have := mul_nonneg i bp
  have bound : 2*(E (2*a)-E (2*b)) ≤ 12*δ*(E (2*a)+1)*(E (2*b)-1) := by grind
  change tan E a≤(1+12*δ)*tan E b
  apply (mul_le_mul_iff_of_pos_left (mul_pos (show 0<E (2*a)+1 by grind)
    (show 0<E (2*b)+1 by grind))).mp
  have := congrArg (fun t:R => (E (2*b)+1)*t) (spec e₀ a)
  have := congrArg (fun t:R => (E (2*a)+1)*(1+12*δ)*t) (spec e₀ b)
  grind

theorem right (l : 17≤100*x) (u : 18≤v) :
    v+1/10≤tan E (5*(x*v))+tan E (x*v)+v*tan E (5*(x*v))*tan E (x*v) := by
  have a := mul_le_mul_of_nonneg_right l (show 0≤v by grind)
  have p : 3≤x*v := by grind
  have q := farTan e₀ p
  have m := compare e₀ (show x*v≤5*(x*v) by grind)
  have j := (range e₀ (show 0≤x*v by grind)).2
  have d := mul_le_mul_of_nonneg_right a (show 0≤1-tan E (x*v) by grind)
  have g := mul_le_mul_of_nonneg_left
    (show 2*tan E (x*v)-1≤tan E (5*(x*v))*tan E (x*v) by
      have := mul_le_mul_of_nonneg_right m (show 0≤tan E (x*v) by grind)
      have := sq_nonneg (a:=tan E (x*v)-1);grind)
    (show 0≤v by grind)
  have := divSolve (show (0:R)<10 by grind) 1
  grind

theorem left (i : 0<v) (l : v≤18) :
    1001*v<1000*(tan E (5*v)+tan E v+v*tan E (5*v)*tan E v) := by
  have z := le_of_lt i
  have q := rational e₀ z
  have a := compare e₀ (show v≤5*v by grind)
  have b₀ := (range e₀ z).1
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a b₀) z
  have x : 1001*v<1000*(2*tan E v+v*tan E v*tan E v) := by
    apply (mul_lt_mul_iff_of_pos_left (power_pos (show 0<1+v by grind) 2)).mp
    have := mul_le_mul_of_nonneg_left (mul z z q q) z
    have := mul_le_mul_of_nonneg_left q (show 0≤1+v by grind)
    have u := mul_le_mul_of_nonneg_left (mul z z l l) z
    have w := mul_le_mul_of_nonneg_left l z;grind
  grind
#print axioms ratio
#print axioms right
#print axioms left
end Twin
