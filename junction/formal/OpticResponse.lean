import OpticDesign
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem loadMatches (e : 0<dot z (real l+real b*V)) (U : C R) :
    Matched z l U (real b*(V*U)) (load z (real l+real b*V)) := by
  let Y := real l+real b*V
  have w : 0<mag (z+Y) := lt_of_le_of_lt (magNN _) (loadGap e)
  unfold Matched
  rw [show minusMode z l U (real b*(V*U))=(z-Y)*U by
      unfold minusMode Y;apply Bridge.ext <;> simp <;> grind,
    show plusMode z l U (real b*(V*U))=(z+Y)*U by
      unfold plusMode Y;apply Bridge.ext <;> simp <;> grind,
    show load z Y*((z+Y)*U)=load z Y*(z+Y)*U by apply Bridge.ext <;> simp <;> grind,
    load,Pole.times w]

def finishLoad (p : Nat → R) (n : Nat) (d y : R) (k : Nat) (V : C R) :=
  real (reference ((grid p n).exit k) n y)+real ((density p n d y k)⁻¹)*V

variable {js : List (Tile R)}
theorem Ordered.transfer (o : Ordered p n d y k js) (m : Plan p n d y)
    (hc : CompleteUnit R) (e : Signal z W (real 1) v U (V*U) js)
    (h : 0≤z.re) (i : mag W≤1) (j : 0<dot z (finishLoad p n d y k V)) :
    v=real (amp p d)*(z*gain ((grid p n).path k W (load z (finishLoad p n d y k V)))-
      real (reference (grid p n) n y)) := by
  have g := o.2.run e (loadMatches (l:=reference ((grid p n).exit k) n y)
    (b:=(density p n d y k)⁻¹) (V:=V) j U)
  rw [o.1] at g
  have s := g.entrance hc m.good h i (loadDisk j)
  unfold finishLoad
  rw [←s]
  have x := Field.mul_inv_cancel (a:=amp p d) (by have := m.ampPos;grind)
  apply Bridge.ext <;> simp <;> grind
#print axioms Ordered.transfer
end Optical
