import RobustTrace
import SwitchBMDiff
import OpticExponential
import ArborTree
import ArborReverse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t x y z h l L B C D X Y K M ξ ρ δ P H : R} {i j k n m : Nat}
variable {f g F G U E w u W Z : R → R}

def ray (E : R → R) (ξ x : R) := E (-(ξ*x))
def mirror (E : R → R) (ξ L x : R) := E (-2*ξ*L+ξ*x)

theorem rayP (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E) (p : 0<ξ) (L : R) :
    Pr L (ray E ξ) (fun x => -ξ*ray E ξ x) := by
  letI : Bridge.Euclidean R:=Classical.choice (Bridge.metric hc)
  have v:=Optical.expInt hc e₀ (Pr.affine hc L (-ξ*L) ξ) (by intro _ _;exact le_of_lt p)
  have t:=Arbor.primitiveRev v hc
  unfold Arbor.rev at t
  rw [show (fun x=>E (-ξ*L+ξ*(L-x)))=ray E ξ by funext x;unfold ray;congr 1;grind,
    show (fun x => -(E (-ξ*L+ξ*(L-x))*ξ))=(fun x => -ξ*ray E ξ x) by
      funext x; unfold ray;rw [show -ξ*L+ξ*(L-x)= -(ξ*x) by grind];grind] at t
  exact t

theorem mirrorP (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E) (p : 0<ξ) (L : R) :
    Pr L (mirror E ξ L) (fun x => ξ*mirror E ξ L x) := by
  letI : Bridge.Euclidean R:=Classical.choice (Bridge.metric hc)
  have v:=Optical.expInt hc e₀ (Pr.affine hc L (-2*ξ*L) ξ) (by intro _ _;exact le_of_lt p)
  rw [show (fun x=>E (-2*ξ*L+ξ*x)*ξ)=(fun x=>ξ*mirror E ξ L x) by
    funext x;unfold mirror;grind] at v
  exact v

theorem rayAt (e₀ : Switch.BM.Exponential E) (ξ : R) : ray E ξ 0=1 := by
  unfold ray; rw [show -(ξ*0)=0 by grind,e₀.zero]

theorem meet (E : R → R) (ξ L : R) : mirror E ξ L L=ray E ξ L := by
  unfold mirror ray;congr 1;grind

theorem mirrorBelow (e₀ : Switch.BM.Exponential E) (p : 0<ξ) (i : Inside L x) :
    mirror E ξ L x ≤ ray E ξ L := by
  have :=mul_le_mul_of_nonneg_left i.2 (le_of_lt p)
  exact e₀.mono (by grind)
#print axioms rayP

end Ripple

