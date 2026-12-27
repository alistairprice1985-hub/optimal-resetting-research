import CorrectQ
import RegLayer
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol GreenArm
namespace Cell
variable {K L m k a b u v d x y e q : R} {w : R → R}
noncomputable def poly (k u x : R) := 15*k^2*u*x^2+10*k*u^3*x+2*u^5
noncomputable def quad (d u v : R) := d*(u^2+u*v+v^2)
noncomputable def fifth (d u v x : R) :=
  (u-v)*(60*x^2+20*d*x*(2*u+v)+d^2*(8*u^2+9*u*v+3*v^2))

theorem adjust (kp : 0<k) (s : u-v=k*d) (t : 2*k*(y-x)=u^2-v^2)
    (r : 3*k*q=u^3-v^3) (p : 15*k^2*e=poly k u x-poly k v y) :
    2*(y-x)=d*(u+v) ∧ 3*q=quad d u v ∧ 60*e=fifth d u v x := by
  have i : 2*(y-x)=d*(u+v) := by
    have := congrArg (fun j => j*(u+v)) s
    dsimp only at this
    exact le_antisymm (YLow.cancel kp (by grind)) (YLow.cancel kp (by grind))
  have z : 3*q=quad d u v := by
    have := congrArg (fun j => j*(u^2+u*v+v^2)) s
    dsimp only at this
    unfold quad
    exact le_antisymm (YLow.cancel kp (by grind)) (YLow.cancel kp (by grind))
  refine ⟨i,z,?_⟩
  have h : k^2*fifth d u v x=4*(poly k u x-poly k v y) := by
    unfold fifth poly
    rw [show 15*k^2*v*y^2=15*v*(k*y)^2 by grind,show 10*k*v^3*y=10*v^3*(k*y) by grind,
      show k^2*((u-v)*(60*x^2+20*d*x*(2*u+v)+d^2*(8*u^2+9*u*v+3*v^2)))=
        (u-v)*(60*(k*x)^2+20*(k*d)*(k*x)*(2*u+v)+(k*d)^2*(8*u^2+9*u*v+3*v^2)) by grind,←s]
    have z : ∃ g : R, 2*g=u^2-v^2 := ⟨k*y-k*x,by grind⟩
    obtain ⟨g,l⟩ := z
    rw [show k*y=k*x+g by grind]
    have id : ∀ j : R, 2*j=u^2-v^2 → (2*j)^2=(u^2-v^2)^2 := by intro j o;rw [o]
    have h1 := congrArg (fun a => a*(40*v^3+120*v*(k*x))) l
    have h2 := congrArg (fun a => a*(15*v)) (id _ l)
    dsimp only at h1 h2
    grind
  have k2 : 0<k^2 := by have := mul_pos kp kp;grind
  exact le_antisymm (YLow.cancel k2 (by grind)) (YLow.cancel k2 (by grind))
#print axioms adjust
end Cell
end Correct
