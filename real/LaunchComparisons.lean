import LaunchReported
import LaunchRates
import PhysicalOrder
import PositionResolution
import FixedLocalBoth
import FixedFrontLaw

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Spacing Spacing.PositionBase Optical.Taper Junction

/-- An extremum condition on the mean obtained from first visits
in a single experiment at all rates, on the specified medium. -/
def Observed (g:Medium w v z b c d e K) (P:(ℝ→ℝ)→ℕ→Prop) (n:ℕ) :=
  ∃π Z, Runs g π Z ∧ P (reported g π Z) n

variable {P:(ℝ→ℝ)→ℕ→Prop}

theorem same (a:Relevant P) (g:Medium w v z b c d e K) (n:ℕ):
    Observed g P n ↔ P (physicalMean g complete) n:=by
  constructor
  · rintro ⟨_,_,u,j⟩
    exact a u.eq n j
  intro j
  obtain ⟨π,Z,u⟩:=existsRuns g
  exact ⟨π,Z,u,a u.eq.symm n j⟩

/-- Move the junction or hold it fixed. The lengths predicate may
require exact lengths, impose upper caps, or lie between the two. -/
def Can (K:ℝ) (lengths:ℝ→ℝ→Prop) (P:(ℝ→ℝ)→ℕ→Prop) (n:ℕ) :=
  ∃d e:ℝ,lengths d e ∧ ∃(w v z:ℝ→ℝ) (b c:ℝ) (g:Medium w v z b c d e K),Observed g P n

def At (K b c:ℝ) (lengths:ℝ→ℝ→Prop) (P:(ℝ→ℝ)→ℕ→Prop) (n:ℕ) :=
  ∃d e:ℝ,lengths d e ∧ ∃(w v z:ℝ→ℝ) (g:Medium w v z b c d e K),Observed g P n

variable {lengths:ℝ→ℝ→Prop}

theorem can (a:Relevant P) : Can K lengths P=Possible K lengths P:=by
  funext n
  apply propext
  constructor
  · rintro ⟨d,e,s,w,v,z,b,c,g,h⟩
    exact ⟨d,e,s,w,v,z,b,c,g,(same a g n).mp h⟩
  rintro ⟨d,e,s,w,v,z,b,c,g,h⟩
  exact ⟨d,e,s,w,v,z,b,c,g,(same a g n).mpr h⟩

theorem atSite (a:Relevant P) : At K b c lengths P=ClassAt K b c lengths P:=by
  funext n
  apply propext
  constructor
  · rintro ⟨d,e,s,w,v,z,g,h⟩
    exact ⟨d,e,s,w,v,z,g,(same a g n).mp h⟩
  rintro ⟨d,e,s,w,v,z,g,h⟩
  exact ⟨d,e,s,w,v,z,g,(same a g n).mpr h⟩

/-- Inclusion of every smooth witness and domination by the capped
maximum for the first-visit objective. -/
theorem positionClasses (full:lengths L₁ L₂)
    (caps:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) (q:ℝ) :
    Classes K b c L₁ L₂ q (At K b c lengths (Achieves q)):=by
  rw [atSite (weakRates q)]
  constructor
  · rintro k i ⟨_,_,_,_,g,_,s⟩
    exact ⟨_,_,full,_,_,_,g,achieves s i⟩
  rintro _ _ ⟨d,e,s,w,v,z,g,u⟩
  exact ⟨_,_,(caps _ _ s).1,(caps _ _ s).2,w,v,z,g,u⟩

theorem atLower (full:lengths L₁ L₂) (n:ℕ) (h:SmoothFixed b c K L₁ L₂ n):
    At K b c lengths GlobalRates n:=by
  obtain ⟨w,v,_,_,g,_,s⟩:=h
  exact ⟨_,_,full,_,_,_,g,(same globalRates g n).mpr s⟩

theorem atUpper (caps:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) (n:ℕ)
    (h:At K b c lengths GlobalRates n):PossibleFixed b c K L₁ L₂ n:=by
  obtain ⟨d,e,s,w,v,z,g,u⟩:=h
  exact ⟨_,_,(caps _ _ s).1,(caps _ _ s).2,w,v,z,g,(same globalRates g n).mp u⟩

#print axioms same
#print axioms can
#print axioms atSite
#print axioms positionClasses

end RealRestart.Launch
