import StoppedReal
import SemigroupMain

namespace RealRestart
open Prism.JunctionLink Arbor Stopped Short.RI.Occ

/-- The physical mean curve is the lifetime curve of a family of unique absorbing
    Feller semigroups. This includes dynamics and all-site means at zero rate. -/
theorem semigroup {w u v : ℝ → ℝ} {b c d e K : ℝ} (g : Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T : ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U : ℝ → Arbor.Tree ℝ)
      (Q : ℝ → ℝ → Obs ℝ → ℝ), ∀ r, 0 ≤ r →
      Dynamics c b d e r (oriented b c w u v) (T r) (U r) ∧
      PositiveLaw w u v b c d e r (Q r) ∧
      (∀ t X, admissible b c d e X → Q r t X = (T r t (readObs b c X)).back 0) ∧
      (U r).back 0 = physicalMean g complete r ∧
      (∀ x, Total (T r) x ↔ x = physicalMean g complete r) :=
  Stopped.semigroupFamily RealRestart.complete g

#print axioms semigroup
end RealRestart

