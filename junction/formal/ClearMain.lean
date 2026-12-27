import ClearOrigin
import ClearResult
import Reflect
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


open Prism.JunctionLink
variable {K : R} {τ : Nat → R}

theorem rise (hc : CompleteUnit R) (g : UniformMedium b c x y K) (v : 0<x+y) :
    Pattern (x+y) (x-y) (2*b-1) := by
  obtain ⟨h,j,l,w,k⟩ := g.lengths
  intro i u s
  unfold value at s ⊢
  rw [show 2*(i+1)+2=2*i+4 by omega] at s ⊢
  rw [show 2*(i+2)+2=2*i+6 by omega]
  exact Reflect.rise hc v (by grind) (by grind) (by grind) (by grind) u s

/-- Sharp positive stationary count and uniqueness of a strictly positive
    local minimizer in every unit-speed Medium, with absent arms allowed. -/
theorem stationary (hc : CompleteUnit R) (g : UniformMedium b c x y K) :
    Conclusion (g.meanTable hc) :=
  conclusion hc g (rise hc g)

theorem contacts (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (v : Roots (Variation.contact (g.meanTable hc) r) n t τ) : n≤3 :=
  (stationary hc g).level hc (g.solved hc).2 v

/-- The numerator/denominator identity also holds at the physical endpoint. -/
theorem coefficients (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (v : 0<x+y) (j : Result g hc f) :
    ∃ A H B, Variation.Data
      (shift (left (x+y) (x-y) (2*b-1))) (shift (right (x+y) (x-y) (2*b-1)))
      (bottom (x+y) (x-y)) (value (x+y) (x-y) (2*b-1)) A H B f ∧
      ∀ r, 0≤r → A r-H r=f r*B r := by
  obtain ⟨A,H,B,q⟩ := fitExact hc g v (rise hc g v)
  have w (r : R) (i : 0≤r) := ratioAtZero j q i
  exact ⟨A,H,B,⟨q.ea,q.ec,q.eb,q.bp,q.ra,q.rc,q.rb,q.coeff,
    fun r i => w r (le_of_lt i),q.pattern⟩,w⟩

/-- Initial coefficient equalities reduce the positive stationary budget. -/
theorem withOrigin (hc : CompleteUnit R) (g : UniformMedium b c x y K) (v : 0<x+y)
    (r : Roots (Stationary (g.meanTable hc)) n t τ)
    (z : ∀ i, i<k → value (x+y) (x-y) (2*b-1) i=value (x+y) (x-y) (2*b-1) (i+1)) :
    n+k≤2 := countInitial hc g v (rise hc g v) r z

theorem localUnique (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (j : Result g hc f) (i : 0<r) (l : 0<t)
    (a : Prism.LocalMinimum f r) (d : Prism.LocalMinimum f t) : r=t := by
  have w (s : R) (p : 0<s) (m : Prism.LocalMinimum f s) :
      Prism.LocalMinimum (g.meanTable hc 0) s := by
    obtain ⟨u,v,h,k,n⟩ := m
    obtain ⟨δ,dp,dl,du⟩ := smaller p (show 0<s-u by grind)
    refine ⟨s-δ,v,by grind,k,?_⟩
    intro z zp yz wz
    rw [←j.positive s p,←j.positive z (by grind)]
    exact n z zp (by grind) wz
  exact (stationary hc g).localUnique i l (w r i a) (w t l d)

theorem globalUnique (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (j : Result g hc f) (i : 0<r) (l : 0<t) (a : Global f r) (d : Global f t) : r=t :=
  localUnique hc g j i l (closedWell a.well) (closedWell d.well)

theorem physicalUnique (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (i : 0<r) (l : 0<t)
    (a : Prism.LocalMinimum (physicalMean g hc) r)
    (d : Prism.LocalMinimum (physicalMean g hc) t) : r=t :=
  localUnique hc g (canonical hc g) i l a d

#print axioms stationary
#print axioms withOrigin
#print axioms contacts
#print axioms coefficients
#print axioms physicalUnique
#print axioms globalUnique
end Clear

