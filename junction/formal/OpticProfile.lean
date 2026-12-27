import OpticPhysical
import RegBasis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.Vol Short.RI
def slope (a h t : R) := a+h*t
def reciprocal (a b h t : R) := b+2*a*t+h*t^2
theorem segmentSlope (l : 0≤a) (m : 0≤slope a h L) (i : 0≤t) (j : t≤L) :
    0≤slope a h t := by
  unfold slope at *
  by_cases u : 0≤h
  · have := mul_nonneg u i;grind
  have := mul_nonneg (show 0≤ -h by grind) (show 0≤L-t by grind)
  grind
theorem recPos (l : 0≤a) (m : 0≤slope a h L) (q : 0<b) (i : 0≤t) (j : t≤L) :
    0<reciprocal a b h t := by
  have h1 := mul_nonneg (segmentSlope l m i j) i
  have h2 := mul_nonneg l i
  unfold reciprocal;unfold slope at h1;grind
theorem recRule (hc : CompleteUnit R) (a b h : R) :
    Pr L (reciprocal a b h) (fun t => 2*slope a h t) := by
  have j := (Pr.ident (L:=L) hc)
  have k := (Pr.affine hc L b (2*a)).plus ((j.product j hc).scale hc h) hc
  have q := k.eq hc ((Pr.affine hc L a h).reg hc |>.scale 2)
    (by intro t _;unfold flux;grind)
  exact q.change (by intro t _;unfold reciprocal;grind)
theorem recProfile (hc : CompleteUnit R) (l : 0≤a) (m : 0≤slope a h L) (q : 0<b)
    (i : 0≤L) (e : h*b=a^2-1) :
    Profile L (fun t => (reciprocal a b h t)⁻¹) (slope a h) (reciprocal a b h) := by
  have j (t : R) (x : 0<t) (y : t<L) : (reciprocal a b h t)⁻¹*reciprocal a b h t=1 :=
    Field.inv_mul_cancel (by have := recPos l m q (le_of_lt x) (le_of_lt y);grind)
  refine ⟨i,?_,j,recRule hc a b h,?_⟩
  · intro t x y
    refine ⟨?_,segmentSlope l m (le_of_lt x) (le_of_lt y)⟩
    apply (mul_le_mul_iff_of_pos_right (recPos l m q (le_of_lt x) (le_of_lt y))).mp
    rw [j _ x y,Semiring.zero_mul];exact zero_le_one
  apply (CP.scalar hc (Pr.affine hc L a h)).change
  intro t x y
  have u : slope a h t^2-1=reciprocal a b h t*h := by unfold slope reciprocal;grind
  rw [u,←Semiring.mul_assoc,j _ x y,Semiring.one_mul]
#print axioms recProfile
end Optical
