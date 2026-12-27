import DiskBand
import DiskGap
import HighCount
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {m : Nat → R → R} {u v' : Nat → R}
variable {M : R → YLow.Jet R} {F : R → R}

/-- The input consists of local Taylor expansions and scalar growth and
    anchor estimates in place of Jensen products and zero counts. -/
def Data (m : Nat → R → R) (n : Nat) (b K Z A D : R) :=
  GapData n Z A D ∨
    ∃ (a h c L : R) (g : Nat → R → R),
      1 ≤ 1024*a ∧ a ≤ Z ∧ a^2 ≤ K*h ∧
      Count.SmallRates m g n h K c L ∧ BandData m n b K a Z (A^3) D

theorem Data.analytic (hc : CompleteUnit R) (h : Data m n b K Z A D) :
    Count.Analytic m n b K Z A D := by
  rcases h with gap|⟨a,r,c,L,g,l,s,t,b,w⟩
  · exact Or.inl (gap.gap hc)
  exact Or.inr ⟨a,r,c,L,g,l,s,t,b,w.large hc (by grind) s⟩

theorem upper (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 1 ≤ A) (hd : 1 ≤ D)
    (d : High.Spectrum K v' F) (path : ∀ r, 0 < r → High.Transfer r (F r) (M r))
    (compat : ∀ r, 0 < r → (M r).d = -m 1 r)
    (der : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (data : ∀ r Z, 0 < r → 1 ≤ K*r → r ≤ 384 → 2*F r = 3 → Z^2 = K*r →
      1 ≤ Z → Data m n r K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 :=
  High.boundedList hc hk ha hd d path compat der roots
    (fun r Z p l h e q z => (data r Z p l h e q z).analytic hc)

#print axioms upper

end DiskProof
