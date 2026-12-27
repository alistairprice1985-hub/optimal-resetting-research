import LatticeClock
import LatticeDerivative
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

def weighted (x : Nat → R) := fun i => ((i+1:Nat):R)*x i

theorem wtPoint (c : Clock a h n) (p : Nat → R) (i : Nat) (j : (i:R)≤2*(n:R)) :
    (weight a p i)^2 ≤ 18*(n:R)^2*(diff p i)^2+50*(p i)^2 := by
  have z := cast_nn (R:=R) i
  have u := c.one
  have k := c.small
  have d := c.range
  have r := mul_le_mul_of_nonneg_left j (show 0≤1-a by grind)
  have q := mul_le_mul_of_nonneg_right d.2.2.2 (cast_nn n)
  have b := mul_nonneg (show 0≤1-a by grind) z
  have e : 0≤1+(1-a)*(i:R) := by grind
  have f : 1+(1-a)*(i:R)≤5 := by grind
  have v : 0≤(i:R)+1 := by grind
  have l : (i:R)+1≤3*(n:R) := by grind
  have := mul_le_mul_of_nonneg_right (YLow.product v v l l) (sq_nonneg (a:=diff p i))
  have := mul_le_mul_of_nonneg_right (YLow.product e e f f) (sq_nonneg (a:=p i))
  have := sq_nonneg (a:=((i:R)+1)*diff p i-(1+(1-a)*(i:R))*p i)
  unfold weight
  rw [Semiring.natCast_succ]
  unfold diff at *
  grind

theorem wtEnergy (c : Clock a h n) (g : Size p m n γ) :
    (n:R)*energy (weight a p) m≤68*γ^2 := by
  have v := g.width
  have l (i : Nat) (j : i<m) : (i:R)≤2*(n:R) := by
    have := natCast_le_natCast_of_le (R:=R) (i+1) m j
    rw [Semiring.natCast_succ] at this;grind
  have k (j : Nat) (t : j≤m) :
      energy (weight a p) j≤18*(n:R)^2*energy (diff p) j+50*energy p j := by
    induction j with
    | zero => simp only [energy,partialSum];grind
    | succ j ih =>
      have := ih (by omega)
      have := wtPoint c p j (l j t)
      simp only [energyStep];grind
  have := mul_le_mul_of_nonneg_left (k m (le_refl _)) (cast_nn n)
  have := g.energy
  have := g.slope
  grind

theorem high (c : Clock a h n) (g : Size p m n γ) (N : Nat) :
    h*(n:R)*energy (weighted (drop (synth a p m))) N≤68*γ^2 := by
  have e : energy (wave a (weight a p) m) N=energy (weighted (drop (synth a p m))) N := by
    unfold energy
    apply congrArg (fun p : Nat → R => partialSum p N)
    funext i
    rw [derivative a g.support];unfold weighted drop;grind
  rw [←e]
  have v := mul_le_mul_of_nonneg_right c.gap (energyNN (wave a (weight a p) m) N)
  have := mul_le_mul_of_nonneg_left (le_trans v (contraction a _ m N)) (cast_nn n)
  have := wtEnergy c g
  grind

#print axioms high

end Optical.Lattice
