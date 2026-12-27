import Certified
import StoppedMain

namespace RealRestart
open Prism.JunctionLink Arbor Stopped Short.RI.Occ

/-- Existence of stopped one-time expectations, for the entire rate family.
The weak generator law is realized by positive linear functionals on
regulated graph observables. Every weak law gives the same finite mean. -/
theorem stopped {w u v : ℝ → ℝ} {b c d e K : ℝ}
    (g : Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ Q : ℝ → ℝ → Obs ℝ → ℝ, ∀ r, 0≤r → PositiveLaw w u v b c d e r (Q r) ∧
      Expected (Q r) (physicalMean g complete r) :=
  Stopped.realized RealRestart.complete g

#print axioms stopped
end RealRestart

