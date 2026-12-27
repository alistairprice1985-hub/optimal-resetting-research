import OpticReal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
/-- Squared transmission of the forward mode across an interface. -/
def transmit (c q : R) := (1-c^2)*((1+c*q)^2)⁻¹
theorem transmitBound (h : 512*norm c≤1) (i : -1≤x) (j : x≤1) :
    1-2*norm c≤transmit c x ∧ (1-2*norm c)*transmit c x≤1 := by
  have q : norm x≤1 := normOf i j
  have u := mul_le_mul_of_nonneg_left q (normNN c)
  rw [←normMul] at u
  have s := normSides (c*x)
  have p : 0<1+c*x := by grind
  have nn := normNN c
  have m : (1-norm c)^2≤(1+c*x)^2 := powWeak (by grind) (by grind) 2
  have n : (1+c*x)^2≤(1+norm c)^2 := powWeak (le_of_lt p) (by grind) 2
  have e : norm c^2=c^2 := by
    unfold norm;rw [magSq,realRe,realIm];grind
  have t := mul_le_mul_of_nonneg_left n (show 0≤1-2*norm c by grind)
  have z := mul_nonneg nn (sq_nonneg (a:=norm c))
  have l := mul_le_mul_of_nonneg_left (show 0≤c^2 from sq_nonneg) (show 0≤1-2*norm c by grind)
  have k := square p
  have w : transmit c x*(1+c*x)^2=1-c^2 := by
    rw [transmit,Semiring.mul_assoc,Field.inv_mul_cancel (by intro hh;rw [hh] at k;grind),Semiring.mul_one]
  constructor
  · apply (mul_le_mul_iff_of_pos_right k).mp
    rw [w]
    have a := congrArg (fun v => norm c*v) e
    dsimp only at a
    grind
  apply (mul_le_mul_iff_of_pos_right k).mp
  rw [Semiring.mul_assoc,w]
  rw [Semiring.one_mul]
  apply le_trans _ m
  have v := sq_nonneg (a:=norm c)
  grind

structure Forward (a s : R) : Prop where
  small : 512*s≤1
  nn : 0≤s
  pos : 0<a
  lower : 3≤5*a*(1-2*s)
  upper : a≤3*(1-2*s)
namespace Forward
theorem bounds (p : Forward a s) : 3≤5*a ∧ a≤3 := by
  have i := p.lower;have j := p.upper;have m := p.nn
  have := mul_nonneg (le_of_lt p.pos) p.nn
  grind
theorem step (p : Forward a s) (l : t+norm c≤s) (tn : 0≤t) (i : -1≤x) (j : x≤1) :
    Forward (a*transmit c x) t := by
  have u := p.small
  have nn := normNN c
  have h : 512*norm c≤1 := by grind
  obtain ⟨g,k⟩ := transmitBound h i j
  have e : 1-2*s≤(1-2*t)*(1-2*norm c) := by have := mul_nonneg tn nn;grind
  have r : 0<transmit c x := by grind
  refine ⟨by grind,tn,mul_pos p.pos r,?_,?_⟩
  · have v := mul_le_mul_of_nonneg_left g (show 0≤1-2*t by grind)
    have m := mul_le_mul_of_nonneg_left (le_trans e v) (le_of_lt p.pos)
    have := p.lower;grind
  have v := mul_le_mul_of_nonneg_left k (show 0≤1-2*t by grind)
  have m := mul_le_mul_of_nonneg_right (show a≤3*((1-2*t)*(1-2*norm c)) by have := p.upper;grind)
    (le_of_lt r)
  grind
end Forward
#print axioms Forward.step
end Optical
