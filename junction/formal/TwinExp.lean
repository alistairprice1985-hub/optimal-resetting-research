import SwitchBMDiff
import MomentsTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}

open Moments

def tan (E:R → R) (x:R) := (E (2*x)-1)*(E (2*x)+1)⁻¹

theorem mul (l : 0≤x) (k : 0≤y) (a : x≤X) (b : y≤Y) : x*y≤X*Y :=
  le_trans (mul_le_mul_of_nonneg_right a k) (mul_le_mul_of_nonneg_left b (le_trans l a))

theorem divSolve (p : 0<x) (y:R) : x*(y/x)=y := by
  rw [Field.div_eq_mul_inv,show x*(y*x⁻¹)=y*(x*x⁻¹) by grind,
    Field.mul_inv_cancel (by grind),Semiring.mul_one]

variable (e₀ : Switch.BM.Exponential E)
include e₀

theorem spec (x:R) : (E (2*x)+1)*tan E x=E (2*x)-1 :=
  by rw [tan,←Field.div_eq_mul_inv];exact divSolve (by have := e₀.pos (2*x);grind) _

theorem range (l : 0≤x) : 0≤tan E x ∧ tan E x≤1 := by
  have u := spec e₀ x;have j := e₀.lower (2*x)
  constructor <;> apply (mul_le_mul_iff_of_pos_left (show 0<E (2*x)+1 by grind)).mp <;> grind

theorem compare (h : x≤y) : tan E x≤tan E y := by
  have p := e₀.mono (show 2*x≤2*y by grind)
  have i := e₀.pos (2*x)
  apply (mul_le_mul_iff_of_pos_left
    (mul_pos (show 0<E (2*x)+1 by grind) (show 0<E (2*y)+1 by grind))).mp
  have j := congrArg (fun t:R => (E (2*y)+1)*t) (spec e₀ x)
  have k := congrArg (fun t:R => (E (2*x)+1)*t) (spec e₀ y)
  grind

theorem rational (l : 0≤x) : x≤(1+x)*tan E x := by
  have q := e₀.lower (2*x)
  have := congrArg (fun t:R => (1+x)*t) (spec e₀ x)
  apply (mul_le_mul_iff_of_pos_left (show 0<E (2*x)+1 by grind)).mp;grind

theorem unitExp : 13*E 1≤37 := by
  obtain ⟨u,y⟩ : ∃ u:R, 16*u=1 := ⟨1/16,divSolve (by grind) _⟩
  have a := mul_le_mul_of_nonneg_left (e₀.lower (-u)) (le_of_lt (e₀.pos u))
  rw [e₀.inverse] at a
  have := congrArg (fun x:R => x*E u) y
  have v : 15*E u≤16 := by grind
  have p := pow_le (show 0<15*E u by have := e₀.pos u;grind) v 16
  have j (i:Nat) : E u^i=E ((i:R)*u) := by
    induction i with
    | zero => rw [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,e₀.zero]
    | succ i ih =>
      rw [Semiring.pow_succ,ih,←e₀.add,Semiring.natCast_succ,show ((i:R)+1)*u=(i:R)*u+u by grind]
  rw [pow_mul_base,j,show ((16:Nat):R)*u=1 by grind] at p
  grind

theorem half (q : 2*x=1) : 25*tan E x≤12 := by
  have u := spec e₀ x
  rw [q] at u
  have := unitExp e₀
  have := e₀.pos 1
  apply (mul_le_mul_iff_of_pos_left (show 0<E 1+1 by grind)).mp;grind

theorem six : 64≤E 6 := by
  have p := pow_le (show (0:R)<2 by grind) (show 2≤E 1 by have := e₀.lower 1;grind) 6
  have a := e₀.add 1 1;have b₀ := e₀.add (1+1) 1;have j := e₀.add (1+1+1) (1+1+1)
  rw [a] at b₀
  rw [show 1+1+1+(1+1+1)=(6:R) by grind,b₀] at j;rw [j];grind

theorem farExp (l : 3≤x) : 64*x≤3*E (2*x) := by
  have p := mul (show (0:R)≤64 by grind) (show 0≤1+(2*x-6) by grind) (six e₀)
    (e₀.lower (2*x-6))
  rw [←e₀.add,show 6+(2*x-6)=2*x by grind] at p;grind

theorem farTan (l : 3≤x) : 9≤10*tan E x ∧ 32*x*(1-tan E x)≤3 := by
  have p := farExp e₀ l
  have q := spec e₀ x
  have a := (range e₀ (show 0≤x by grind)).2
  have := mul_le_mul_of_nonneg_right p (show 0≤1-tan E x by grind)
  refine ⟨?_,by grind⟩
  apply (mul_le_mul_iff_of_pos_left (show 0<E (2*x)+1 by grind)).mp;grind
#print axioms farTan
#print axioms half
end Twin
