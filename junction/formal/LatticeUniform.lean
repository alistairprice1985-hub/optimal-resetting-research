import LatticeGrid
import LatticeApprox
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem scaledEnergy (p : Nat → R) (m : Nat) (j : ∀ i,i<m →
    -γ≤t*p i ∧ t*p i≤γ) : t^2*energy p m≤(m:R)*γ^2 := by
  induction m with
  | zero => simp only [energy,partialSum,Semiring.natCast_zero];grind
  | succ m ih =>
    have := ih (fun i q => j i (by omega))
    have y := j m (by omega)
    have := mul_nonneg (show 0≤γ+t*p m by grind) (show 0≤γ-t*p m by grind)
    rw [energyStep,Semiring.natCast_succ]
    grind

/-- Sufficient interpolation constraints stated as two-sided scalar bounds.
    The second one includes the jump from the last coefficient to zero. -/
theorem Size.ofUniform (i : 0<n) (g : 0<γ) (l : m≤2*n+1) (h : stop m p)
    (b : ∀ k,k<m → -γ≤(n:R)*p k ∧ (n:R)*p k≤γ)
    (d : ∀ k,k<m → -γ≤(n:R)^2*(p (k+1)-p k) ∧ (n:R)^2*(p (k+1)-p k)≤γ) :
    Size p m n (2*γ) := by
  have v := natCast_le_natCast_of_le (R:=R) _ _ l
  rw [Semiring.natCast_succ,Semiring.natCast_mul,show ((2:Nat):R)=2 by grind] at v
  have j := natCast_le_natCast_of_le (R:=R) _ _ i
  rw [Semiring.natCast_one] at j
  have := mul_le_mul_of_nonneg_right (show (m:R)≤4*(n:R) by grind) (sq_nonneg (a:=γ))
  refine ⟨by grind,l,h,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_left (show 0<(n:R) by grind)).mp
    have := scaledEnergy p m b
    grind
  apply (mul_le_mul_iff_of_pos_left (show 0<(n:R) by grind)).mp
  have := scaledEnergy (γ:=γ) (t:=(n:R)^2) (diff p) m d
  grind

#print axioms Size.ofUniform
end Optical.Lattice
