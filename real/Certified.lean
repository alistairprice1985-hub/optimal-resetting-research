import Junction
import Applications
import JunctionLinkZero
import BandSpatial

namespace RealRestart
open Prism.JunctionLink Arbor

/-- The canonical physical mean, existence of an optimum, identification
    for every stopped law and both quantitative bounds on all minima. -/
theorem canonical {w u v : ℝ → ℝ} {b c d e K : ℝ}
    (g : Medium w u v b c d e K) :
    Result g RealRestart.complete (physicalMean g RealRestart.complete) :=
  Prism.JunctionLink.canonical RealRestart.complete g

#print axioms RealRestart.canonical
#print axioms RealRestart.shorter
#print axioms RealRestart.shrinking
#print axioms RealRestart.correction
#print axioms RealRestart.regulated
#print axioms RealRestart.sharpBoth
#print axioms Band.nearThreshold
end RealRestart

