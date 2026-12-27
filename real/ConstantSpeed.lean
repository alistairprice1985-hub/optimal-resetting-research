import Certified
import ClearEndpoint

namespace RealRestart
open Prism.JunctionLink Moments Clear

variable {b c x y K r t m : ℝ} {n k : ℕ} {τ : ℕ → ℝ}

/-- A unit-density Y tree cannot have two distinct positive local minima. -/
theorem constantLocal (g : UniformMedium b c x y K) (i : 0<r) (j : 0<t)
    (a : Prism.LocalMinimum (physicalMean g complete) r)
    (d : Prism.LocalMinimum (physicalMean g complete) t) : r=t :=
  Clear.physicalUnique complete g i j a d

theorem constantGlobal (g : UniformMedium b c x y K) (i : 0<r) (j : 0<t)
    (a : Global (physicalMean g complete) r)
    (d : Global (physicalMean g complete) t) : r=t :=
  Clear.globalUnique complete g (Prism.JunctionLink.canonical complete g) i j a d

theorem constantStationary (g : UniformMedium b c x y K)
    (q : Roots (Stationary (g.meanTable complete)) n t τ) : n≤2 :=
  (Clear.stationary complete g).count q

theorem constantEndpoint (g : UniformMedium b c x y K)
    (q : Roots (Stationary (g.meanTable complete)) n t τ)
    (p : Clear.Flat (physicalMean g complete) k) : n+k≤2 :=
  Clear.endpointBudget complete g (Prism.JunctionLink.canonical complete g) q p

theorem constantContacts (g : UniformMedium b c x y K)
    (q : Roots (Variation.contact (g.meanTable complete) m) n t τ) : n≤3 :=
  Clear.contacts complete g q

#print axioms constantLocal
#print axioms constantGlobal
#print axioms constantStationary
#print axioms constantEndpoint
#print axioms constantContacts
end RealRestart
