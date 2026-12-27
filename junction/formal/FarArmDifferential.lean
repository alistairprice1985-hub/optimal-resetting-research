import ShortSlope
import SwitchBMDiff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem short (p : Critical.Diff f g) : Short.D f g := by
  refine ⟨fun x=>f (x-1),fun x=>g (x-1),?_,?_⟩
  · intro x _
    obtain ⟨u,v,d⟩:=p (x-1)
    refine ⟨1,zero_lt_one,u,v,?_⟩
    intro h _ _
    dsimp only
    rw [show x+h-1=x-1+h by grind,d]
  intro x _;dsimp only;rw [show x+1-1=x by grind];exact ⟨rfl,rfl⟩

theorem expLinear (e₀ : Switch.BM.Exponential E) (a b : R) :
    Short.D (fun x=>E (a*x+b)) (fun x=>a*E (a*x+b)) := by
  simp only [e₀.add]
  exact ((short (e₀.linear a)).mul (Short.D.const _)).eq (by intro x _;grind)

theorem scale (p : Short.D f g) (a : R) : Short.D (fun x=>a*f x) (fun x=>a*g x) :=
  ((Short.D.const _).mul p).eq (by intro x _;grind)

theorem shiftBy (a : R) : Short.D (fun x=>x-a) (fun _=>1) :=
  (Short.D.id.sub (Short.D.const a)).eq (by intro x _;grind)

theorem square (p : Short.D f g) :
    Short.D (fun x=>(f x)^2) (fun x=>2*g x*f x) := by
  rw [show (fun x=>(f x)^2)=(fun x=>f x*f x) by funext;grind]
  exact (p.mul p).eq (by intro x _;grind)

theorem rise (hc : CompleteUnit R) (d : Short.D f g)
    (j : 0≤a) (k : a<b) (z : f a=0)
    (h : ∀ t,a<t → t<b → 0<g t) : 0<f b := by
  have :=d.strict hc j k h;grind
#print axioms expLinear

end FarArm

