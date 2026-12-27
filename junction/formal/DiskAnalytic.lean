import DiskRepeat
import DiskZero
import DiskBand
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F : Plane R} {m : Nat → R → R} {u v' : Nat → R}

/-- Unrestricted Taylor coefficients to finite order, with a real-axis
    comparison. No vanishing condition on the complex coefficients. -/
structure Traced (F : Plane R) (f : R → R) (K Z r : R) (n : Nat) : Prop where
  jets : ∀ x y, rad Z x y < r^2 → TaylorData F x y n
  link : ∀ x, 0 < x → rad Z x 0 < r^2 → Trace K f F x

theorem Traced.interior (hc : CompleteUnit R) (hk : 0 < K)
    (l : Traced F (m 1) K Z r n) (d : Moments.Ladder m (k+1))
    (roots : Moments.Roots (Moments.Stationary m) k b u)
    (s : Count.Scaled u v' k K) (p : ∀ i, i < k → 0 < v' i)
    (kn : k ≤ n) : Interior F Z r v' k := by
  intro x y h
  apply (l.jets x y h).series (Nat.le_trans (mult_le _ _ _ _) kn)
  rcases multAxis v' x y k with a|a
  · exact Or.inl a
  refine Or.inr ⟨a,?_⟩
  subst y
  intro j hj
  obtain ⟨i,z,q,e⟩ := repeatOrder hc hk d roots s hj
  have t := p i z
  rw [q] at t
  have sq := s i z
  rw [q] at sq
  exact (l.link x t h).order t hk sq e

def NearData (m : Nat → R → R) (K Z a B : R) (n : Nat) :=
  ∃ (w v r L : R) (k p : Nat) (F : Plane R),
    Count.Disk Z a w v r ∧ Traced F (m 1) K Z r n ∧ PolynomialGrowth F Z r L k ∧
    0 < F w v ∧ L*(rad (-1) w v)^k ≤ 2^p*F w v ∧ (p:R) ≤ B

theorem NearData.witness (hc : CompleteUnit R) (hk : 0 < K)
    (l : NearData m K Z a B n) (d : Moments.Ladder m (k+1))
    (roots : Moments.Roots (Moments.Stationary m) k b u)
    (s : Count.Scaled u v' k K) (p : Count.Band v' k a Z)
    (kn : k ≤ n) : Witness v' k Z a B := by
  obtain ⟨w,v,r,L,i,j,G,h,g,o,e,f,y⟩ := l
  have hp := h.pos
  have u := g.interior hc hk d roots s (fun i hi => lt_of_lt_of_le hp (p i hi).1) kn
  exact ⟨w,v,r,L,i,j,G,h,u,o,e,f,y⟩

theorem NearData.shifted {S : Nat → R → R} (hc : CompleteUnit R) (hk : 0 < K)
    (l : NearData (Count.weighted S m) K Z a B n) (d : Moments.Ladder m (n+1))
    (ds : Moments.Ladder S n) : Shifted S m n a Z B K b := by
  intro j hj y t band scale roots
  have pre : Moments.Ladder (Count.weighted S m) (j+1) :=
    fun i hi => Count.weightedDer ds d i (by omega)
  exact l.witness hc hk pre roots scale band (by omega)

#print axioms Traced.interior
#print axioms NearData.shifted

end DiskProof
