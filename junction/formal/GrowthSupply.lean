import GrowthWindow
import GrowthPowers
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace Growth
variable (w₀ : Growth n H s D d t h B)
include w₀

open GrowthPower

theorem damp (exp : Switch.BM.Exponential E) (eq : ε*(2:R)^(120*n)=1) :
    (2:R)^(200*n)*E (-s/(2*d))≤ε := by
  have l : 0<2*d := by have := w₀.dp; grind
  have m : ((320*n:Nat):R)≤s/(2*d) := by
    apply (mul_le_mul_iff_of_pos_right l).mp
    rw [Semiring.natCast_mul,Field.div_eq_mul_inv,Semiring.mul_assoc s,
      Field.inv_mul_cancel (show 2*d≠0 by grind)]
    have := w₀.length; have := mul_pos w₀.np w₀.dp; grind
  have grow (x y:R) (p : x≤y) : E x≤E y := by
    have u := mul_le_mul_of_nonneg_left (show 1≤E (y-x) by
      have := exp.lower (y-x); grind) (le_of_lt (exp.pos x))
    rw [Semiring.mul_one,←exp.add,show x+(y-x)=y by grind] at u; exact u
  have k := le_trans (expN exp _) (grow _ _ m)
  have j := mul_le_mul_of_nonneg_right k (le_of_lt (exp.pos (-s/(2*d))))
  rw [←exp.add,show s/(2*d)+ -s/(2*d)=0 by rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv];grind,
    exp.zero,show 320*n=200*n+120*n by omega, Semiring.pow_add] at j
  apply (mul_le_mul_iff_of_pos_right (two (R:=R) (120*n))).mp
  rw [eq]; grind

theorem tariff (a : 1≤12*α) (p : 0<e) (eq : e*(2:R)^(90*n)=1) :
    48*e*(8:R)^n≤t*α := by
  have q := mul_le_mul_of_nonneg_left (mass (R:=R) w₀.dim) (le_of_lt p)
  rw [eq] at q
  have u : 576*e*(8:R)^n≤t := by
    have pos : 0<10^44*(n:R)^2 := mul_pos (by grind) (power_pos w₀.np _)
    apply (mul_le_mul_iff_of_pos_left pos).mp
    have := w₀.price; grind
  have := mul_le_mul_of_nonneg_left a (le_of_lt w₀.tp); grind

theorem supply (a : 1≤12*α) (b : α≤2) :
    ∃ ε e, Supply n s d t α ε e := by
  obtain ⟨ε,p,l⟩ : ∃ ε:R, 0<ε ∧ ε*2^(120*n)=1 :=
    ⟨_,inv_pos_iff.mpr (two _),Field.inv_mul_cancel (by have := two (R:=R) (120*n); grind)⟩
  let e := (2:R)^(30*n)*ε
  have ep : 0<e := mul_pos (two _) p
  have u : e*(2:R)^(90*n)=1 := by
    unfold e
    rw [show (2:R)^(30*n)*ε=ε*(2:R)^(30*n) by grind,Semiring.mul_assoc,←Semiring.pow_add,
      show 30*n+90*n=120*n by omega,l]
  have sm := w₀.tariff a ep u
  have fee₁ : 17^(n+1)*256*ε≤e :=
    mul_le_mul_of_nonneg_right (fee w₀.dim) (le_of_lt p)
  have v : 32*ε≤d*e := by
    have f : 256*10^12*(n:R)*ε≤e :=
      mul_le_mul_of_nonneg_right (width w₀.dim) (le_of_lt p)
    have j := mul_le_mul_of_nonneg_left f (le_of_lt w₀.dp)
    have i := mul_le_mul_of_nonneg_right w₀.low (le_of_lt p)
    rw [←w₀.units] at i; grind
  have g := mul_le_mul_of_nonneg_left b (le_of_lt w₀.tp)
  have c := mul_le_mul_of_nonneg_right g (sq_nonneg (a:=(n:R)))
  have price := w₀.price
  refine ⟨ε,e,ep,p,?_,fee₁,v,sm,by grind,?_,by grind,by rw [l]; exact le_refl _,?_,fun _ exp => w₀.damp exp l⟩
  · have x : (1:R)≤8^n := by
      have t₁ := inc (R:=R) (i:=0) (j:=3*n) (by omega)
      rw [Semiring.pow_zero,←pow_mul_exp,show (2:R)^3=8 by grind] at t₁; exact t₁
    have := mul_le_mul_of_nonneg_left x (le_of_lt ep)
    have := mul_le_mul_of_nonneg_right w₀.tiny (le_of_lt ep); grind
  · have := w₀.length; have := mul_pos w₀.np w₀.dp; grind
  · intro A small
    by_cases neg : A≤0
    · have m := mul_le_mul_of_nonneg_left neg (le_of_lt (power_pos (show (0:R)<17 by grind) (n+1)))
      rw [Semiring.mul_zero] at m;exact le_trans m (le_of_lt ep)
    have f := mul_le_mul_of_nonneg_right (disk (R:=R) w₀.dim) (show 0≤A by grind)
    apply le_trans f
    apply (mul_le_mul_iff_of_pos_right (two (R:=R) (90*n))).mp
    rw [u,show (2:R)^(10*n)*A=A*(2:R)^(10*n) by grind,Semiring.mul_assoc,←Semiring.pow_add,
      show 10*n+90*n=100*n by omega]
    exact small

#print axioms supply
end Growth
end Optical.Taper
