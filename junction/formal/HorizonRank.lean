import MeshSingle
import PrismLoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
open Bridge DiskProof Moments
namespace Horizon
variable [Euclidean R] {μ ω : Nat → R}

open Count
/-- The cell bound also holds when the length parameter is below one. -/
theorem cellStrict {l m u : R} (h : Cell l m A p) (hu : 0 < u) (a1 : 0 < A)
    (hp : u*A < (p:R)) : u^2*(l*m) < 1 := by
  obtain ⟨W,M,w,m1,v,e⟩ := h.block
  have wm := mul_pos w m1
  have sq := sq_nonneg (a:=(p:R)*(l*M-m*W))
  have eq : ((p:R)*(l*M+m*W))^2 = (2*(W*M))^2 := by rw [e]
  have ineq : (p:R)^2*(l*m) ≤ W*M := by
    apply (mul_le_mul_iff_of_pos_left wm).mp
    have el : ((p:R)*(l*M+m*W))^2 ≤ (2*(W*M))^2 := by rw [eq]; exact le_refl _
    clear e eq
    grind
  have p0 := mul_pos hu (show 0 < A by grind)
  have sq1 := mul_pos (show 0 < (p:R)-u*A by grind) (show 0 < (p:R)+u*A by grind)
  have sq2 := mul_pos (show (0:R) < p by grind) (show (0:R) < p by grind)
  have hq := mul_le_mul_of_nonneg_left ineq (sq_nonneg (a:=u))
  have hq2 := mul_le_mul_of_nonneg_left v (sq_nonneg (a:=u))
  apply (mul_lt_mul_iff_of_pos_left sq2).mp
  grind

theorem narrowRank {m : Mesh R} {u : R} (hu : 0 < u) (a1 : 0 < A)
    (hp : u*A < (p:R)) (h : SpectralData m n k u)
    (cells : ∀ i, i < k → Cell (m.len i) (m.mass i) A p) : n ≤ k := by
  by_cases e : n ≤ k
  · exact e
  obtain ⟨v,l,t,z⟩ := Count.kernel _ h.linear (show k < n by omega)
  have a := h.positive v l t
  have b := h.rayleigh v l
  have q := mul_pos (power_pos hu 2) a
  have w : ∀ i, i < k → 0 ≤ m.kinetic v i ∧
      (m.kinetic v i = 0 → u^2*m.weightedMass v i ≤ 0) ∧
      (0 < m.kinetic v i → u^2*m.weightedMass v i < m.kinetic v i) := by
    intro i hi
    obtain ⟨nn,le⟩ := h.restriction v l i hi (z i hi)
    have s := mul_le_mul_of_nonneg_left le (sq_nonneg (a:=u))
    refine ⟨nn,?_,?_⟩
    · intro he; rw [he] at s; grind
    · intro hg
      have := mul_lt_mul_of_pos_right (cellStrict (cells i hi) hu a1 hp) hg
      grind
  have r := strict_sum (k:=k) (x:=fun i => u^2*m.weightedMass v i) (y:=m.kinetic v) w
  rw [sum_scale] at r
  grind


#print axioms narrowRank
end Horizon

end Prism
