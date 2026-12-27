import SwitchBMDecay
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


structure Duo (E : R → R) (a b p q A B X Y Z : R) : Prop where
  e : Exponential E
  ap : 0<a
  ab : a<b
  pp : 0<p
  qp : 0<q
  sum : p+q=1
  ae : A=E (-a)
  be : B=E (-b)
  xeq : X=p*A+q*B
  yeq : Y=p*A*A+q*B*B
  xp : 0<X
  xu : X<1
  yp : 0<Y
  yu : Y<1
  first : 100001*(p*a*A+q*b*B)=2*X*(1-X)
  second : 100001*(p*a*A*A+q*b*B*B)=Y*(1-Y)
  gap : 100001*(Z-X)≤(b*b-1)*X*(1-Z)
  test : 1≤b → p*A+q*E (-1)≤Z

variable {A B X Y Z : R}

namespace Duo
variable (d : Duo E a b p q A B X Y Z)
include d

theorem values : 0<A ∧ A≤1 ∧ 0<B ∧ B≤1 := by
  have e := d.e
  have u := d.ap
  have v := d.ab
  rw [d.ae,d.be]
  exact ⟨e.pos _,by have := e.strict (show -a<0 by grind); have := e.zero; grind,
    e.pos _,by have := e.strict (show -b<0 by grind); have := e.zero; grind⟩

theorem aBound : 100001*a≤1-Y := by
  have p := d.yp; have h := d.values.2.2.1
  have := mul_pos (mul_pos (mul_pos d.qp (show 0<b-a by have := d.ab; grind)) h) h
  have := d.second
  have := congrArg (fun t => a*t) d.yeq
  apply (mul_le_mul_iff_of_pos_right p).mp
  grind

theorem tinyFirst : 100*p*(1-A)≤1-X := by
  have := d.aBound
  have l := d.ap; have := d.yp
  have k := smallDecay d.e l (by grind)
  rw [←d.ae] at k
  have := mul_le_mul_of_nonneg_left k (le_of_lt d.pp)
  have h := mul_pos (mul_pos d.qp (lt_trans d.ap d.ab)) d.values.2.2.1
  have := d.first; have u := d.xu
  have := mul_pos (show 0<1-X by grind) (show 0<1-X by grind)
  grind

theorem far : 2<b := by
  have := d.tinyFirst
  by_cases h : 2<b
  · exact h
  have k := smallDecay d.e (lt_trans d.ap d.ab) (by grind)
  rw [←d.be] at k
  have := mul_le_mul_of_nonneg_left k (le_of_lt d.qp)
  have := d.first; have u := d.xu
  have := d.xeq; have := d.sum
  have := mul_pos (mul_pos d.pp d.ap) d.values.1
  have := mul_pos (show 0<1-X by grind) (show 0<1-X by grind)
  grind

theorem slack : 1-X≤2*q ∧ 1-Y≤q+2*p*(1-A) := by
  have h := d.values
  have := mul_pos d.qp h.2.2.1
  have := mul_pos (mul_pos d.qp h.2.2.1) h.2.2.1
  have u : 0≤1-A := by grind
  have := mul_nonneg (le_of_lt d.pp) (mul_nonneg u u)
  have := d.tinyFirst; have := d.xeq; have := d.yeq; have := d.sum
  have := d.qp
  grind

theorem scale : 100001≤16*b*b*X := by
  have h := d.far
  have k := d.test (by grind)
  have j := d.e.mono (show -b≤ (-1:R)+ -1 by grind)
  rw [d.e.add,←d.be] at j
  have a := expLower d.e
  have n := d.e.inverse 1
  have m := mul_le_mul_of_nonneg_right (d.e.lower 1) (le_of_lt (d.e.pos (-1)))
  have y := mul_le_mul_of_nonneg_right (show 2*E (-1)≤1 by grind) (le_of_lt (d.e.pos (-1)))
  have g := mul_le_mul_of_nonneg_left (show 1≤8*(E (-1)-B) by grind) (le_of_lt d.qp)
  have := d.xeq; have qp := d.qp
  have l : q≤8*(Z-X) := by grind
  have z := d.slack.1
  have t := d.gap
  have v := mul_lt_mul_of_pos_left h (show 0<b by grind)
  have w := mul_le_mul_of_nonneg_left (show 1-Z≤2*q by grind)
    (le_of_lt (mul_pos (show 0<b*b-1 by grind) d.xp))
  have := mul_pos qp d.xp
  apply (mul_le_mul_iff_of_pos_right qp).mp
  grind

theorem impossible : False := by
  have s := d.scale
  have h := d.far
  have v := d.xu
  have u : 75≤b := by
    have := mul_le_mul_of_nonneg_left (le_of_lt v) (le_of_lt (mul_pos (show 0<b by grind) (show 0<b by grind)))
    by_cases z : 75≤b
    · exact z
    have := mul_pos (show 0<75-b by grind) (show 0<75+b by grind)
    grind
  have g := largeDecay d.e u
  rw [←d.be] at g
  have a0 := d.aBound
  have w := mul_le_mul_of_nonneg_right s
    (le_of_lt (mul_pos (mul_pos d.qp (show 0<b by grind)) d.values.2.2.1))
  have t := mul_le_mul_of_nonneg_right g.1 (le_of_lt (mul_pos d.qp d.xp))
  have za := d.xeq; have zq := d.sum; have nx := d.xu
  have j := mul_le_mul_of_nonneg_left g.2 (le_of_lt d.qp)
  have i := d.slack.2; have := d.tinyFirst
  have := mul_nonneg (le_of_lt d.pp) (show 0≤1-A by have := d.values.2.1; grind)
  have l : 4*(1-Y)+q<8*(1-X) := by grind
  have y := mul_lt_mul_of_pos_right l d.xp
  have := mul_le_mul_of_nonneg_right a0 (le_of_lt d.xp)
  have := mul_pos (mul_pos (mul_pos d.qp d.ap) d.values.2.2.1) (show (0:R)<100001 by grind)
  have := congrArg (fun z => a*z) d.xeq
  have := d.first
  grind

#print axioms impossible
end Duo
end Switch.BM
