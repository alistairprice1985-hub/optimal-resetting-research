import LatticeMixed
import LatticeProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem interpolate (v : 0≤a) (w : a<1) (e : 0≤x) (h : 0≤y) (n : 0≤X) (j : 0≤Y)
    (k : (1+a)*x≤4*(1-a)*c) (l : (1-a)*x≤4*d)
    (g : (1-a^2)*y≤X+4*(1-a)^2*Y) :
    x*y≤4*c*X+16*d*Y := by
  have r := mul_nonneg (mul_nonneg v (show 0≤1-a by grind)) h
  have s := mul_nonneg v e
  have u := mul_le_mul_of_nonneg_right (show (1-a)*y≤X+4*(1-a)^2*Y by grind) e
  have b := mul_le_mul_of_nonneg_right (show x≤4*(1-a)*c by grind) n
  have t := mul_le_mul_of_nonneg_right l (mul_nonneg (show 0≤1-a by grind) j)
  apply (mul_le_mul_iff_of_pos_left (show 0<1-a by grind)).mp
  grind

/-- An estimate with no restriction on resolution relative to degree.
    The two budgets are the energy of the coefficient tails and
    the discrete derivative energy. -/
theorem rough (v : 0≤a) (w : a<1) (hp : stop (m+1) p) (N : Nat) :
    let M := ((m+1:Nat):R)
    let E := energy p (m+1)
    let C := energy (accum (drop p) m) m
    let D := energy (diff p) (m+1)
    energy (drop (synth a p (m+1))) N*energy (weighted (drop (synth a p (m+1)))) N≤
      4*C*(2*M^2*D+4*E)+16*E*(M^2*E) := by
  dsimp only
  have u := le_trans (slopeEnergy a hp N) (slopeUpper a p (m+1))
  refine interpolate v w (energyNN _ _) (energyNN _ _) ?_ ?_
    (levelEnergy a v w hp N) (mainEnergy a v w p (m+1) N) ?_
  · have := mul_nonneg (sq_nonneg (a:=((m+1:Nat):R))) (energyNN (diff p) (m+1))
    have := energyNN p (m+1);grind
  · exact mul_nonneg sq_nonneg (energyNN _ _)
  grind

#print axioms rough

end Optical.Lattice
