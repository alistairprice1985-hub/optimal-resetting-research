import HorizonCompact
import FixedMesh
import HorizonMesh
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

/-- The physical mass enters without replacing it by the product
    of length and maximum density. -/
theorem massCompact (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (p : Load L K ρ U) (l : 0<L) (short : L≤1) (ht : 0<t)
    (u : 0<D) (cost : L*I ρ L≤K*D^2) :
    ∃ μ ω n, Backdrop.Pool μ ω s K U ∧ Bridge.Trunc μ (10*t) n ∧
      (n:R)≤1+10*t*D := by
  rcases p.actual 1 zero_lt_one with ⟨z,_⟩|⟨g,q,_⟩
  · grind
  have bound : L*g.densityMass 0 L≤D^2 := by
    apply (mul_le_mul_iff_of_pos_left (show 0<K by grind)).mp
    rw [show K*(L*g.densityMass 0 L)=L*(K*g.densityMass 0 L) by grind,
      g.massScale,g.speed.variation.zero hc (le_of_lt g.len)]
    grind
  have w := actualPool hc hk h p q
  obtain ⟨n,c⟩ := truncate w (10*t)
  refine ⟨_,_,n,w,c,?_⟩
  have y : 0<10*t := by grind
  obtain ⟨j,m,v⟩ := stepCount hc (zero_lt_one (R:=R)) (mul_pos y u)
  rw [Semiring.mul_one] at m v
  have a : 0<j := by
    by_cases e : j=0
    · rw [e,Semiring.natCast_zero] at m
      have := mul_pos y u; grind
    omega
  obtain ⟨M,d,l⟩ := massLayout g short a n bound
  have b := narrowRank y u m (d.orthogonal.spectral c.low d.cover) l
  have := natCast_le_natCast_of_le (R:=R) _ _ b
  grind

#print axioms massCompact
end Horizon

end Prism

