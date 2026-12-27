import VariationSmooth
import PrismOptima
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}

structure Model (X Y m : Nat→R→R) : Prop where
  smooth : Smooth X Y
  ladder : ∀ n,Ladder m n
  base : ∀ x,0<x → X 0 x=m 0 x*Y 0 x

namespace Model
variable (p : Model X Y m)
include p
theorem differences (i : Nat) :
    Der (m i) (fun x=> -((i+1:Nat):R)*m (i+1) x) :=
  p.ladder (i+1) _ (by omega)

theorem one (h : 0<x) :
    X 1 x=m 0 x*Y 1 x-m 1 x*Y 0 x := by
  have e := (Prism.der (p.smooth.num 0)).unique
    ((p.differences 0).mul (Prism.der (p.smooth.den 0))) p.base h
  rw [Semiring.natCast_succ,Semiring.natCast_zero] at e
  grind

theorem two (h : 0<x) :
    X 2 x=m 0 x*Y 2 x-2*m 1 x*Y 1 x+2*m 2 x*Y 0 x := by
  have e := (Prism.der (p.smooth.num 1)).unique
    (((p.differences 0).mul (Prism.der (p.smooth.den 1))).sub
      ((p.differences 1).mul (Prism.der (p.smooth.den 0)))) (fun _ i=>p.one i) h
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at e
  grind

theorem three (h : 0<x) :
    X 3 x=m 0 x*Y 3 x-3*m 1 x*Y 2 x+6*m 2 x*Y 1 x-6*m 3 x*Y 0 x := by
  have e := (Prism.der (p.smooth.num 2)).unique
    ((((p.differences 0).mul (Prism.der (p.smooth.den 2))).sub
      (((Der.const 2).mul (p.differences 1)).mul (Prism.der (p.smooth.den 1)))).add
      (((Der.const 2).mul (p.differences 2)).mul (Prism.der (p.smooth.den 0))))
    (fun _ i=>p.two i) h
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at e
  grind

omit p in
theorem vanishes (s : Smooth X Y) (h : 0<x) (a : X i x=t*Y i x)
    (b : X (i+1) x=t*Y (i+1) x) : osc X Y i x=0 := by
  have k := s.pos (i+1) x (le_of_lt h)
  rw [osc,b,a,Semiring.mul_assoc t,Field.mul_inv_cancel (by grind)]
  grind

theorem first (h : 0<x) (z : m 1 x=0) : osc X Y 0 x=0 :=
  vanishes p.smooth h (p.base x h) (by have := p.one h;rw [z] at this;grind)

theorem second (h : 0<x) (z : m 1 x=0) (w : m 2 x=0) : osc X Y 1 x=0 :=
  vanishes (t:=m 0 x) p.smooth h
    (by have := p.one h;rw [z] at this;grind)
    (by have := p.two h;rw [z,w] at this;grind)

theorem third (h : 0<x) (z : m 1 x=0) (w : m 2 x=0) (q : m 3 x=0) :
    osc X Y 2 x=0 :=
  vanishes (t:=m 0 x) p.smooth h
    (by have := p.two h;rw [z,w] at this;grind)
    (by have := p.three h;rw [z,w,q] at this;grind)
end Model
end Variation
