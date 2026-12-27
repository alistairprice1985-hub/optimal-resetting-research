import DiskBlaschke
import DiskJensen
import CountUpper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Count
variable {m S : Nat → R → R}

def Shifted (S m : Nat → R → R) (n : Nat) (a Z B K b : R) :=
  ∀ k, k < n → ∀ y t : Nat → R, Band y k a Z → Scaled t y k K →
    Moments.Roots (fun j => Count.weighted S m (j+1)) k b t →
      Witness y k Z a B

/-- Replaces both large-band product assumptions by scalar growth,
    anchor and local Taylor data. -/
def BandData (m : Nat → R → R) (n : Nat) (b K a Z A D : R) :=
  ∀ k, k ≤ n → ∀ u x, Moments.Roots (Moments.Stationary m) k b u →
    Scaled u x k K → Band x k a Z →
    HighWitness x k Z A ∧
    (Witness x k Z a (A*D) ∨ ∃ S, Moments.Ladder S k ∧ Shifted S m k a Z (A*D) K b)

theorem BandData.large (hc : CompleteUnit R) (ha : 0 < a) (hz : a ≤ Z)
    (l : BandData m n b K a Z A D) : LargeRates m n b K a Z A D := by
  intro k hk u x r t q
  obtain ⟨high,low⟩ := l k hk u x r t q
  refine ⟨high.bound hc (by grind) q ha,?_⟩
  rcases low with w|⟨S,d,v⟩
  · exact Or.inl (w.bound hc q)
  exact Or.inr ⟨S,d,fun j l y s h u r => (v j l y s h u r).bound hc h⟩

#print axioms BandData.large

end DiskProof
