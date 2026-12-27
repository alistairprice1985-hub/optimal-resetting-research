import RegSign
import RegLayer
import CorrectLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol
namespace Barrier
variable {r y z t x l k K L a b : R} {w f g F : R → R}
theorem riseOpen (hc : CompleteUnit R) (p : Pr L F f)
    (ha : 0≤a) (ab : a≤b) (bl : b≤L) (h : ∀ t, a<t → t<b → 0≤f t) : F a≤F b := by
  obtain ⟨K,hk,z⟩ := p.ok.bound
  apply Short.RI.tight (show 0<2*K by grind)
  intro e he
  by_cases q : a+e≤b-e
  · have u := rise hc p (show 0≤a+e by grind) q (by grind)
      (fun t i j => h t (by grind) (by grind))
    have := p.increment hc ha (show a≤a+e by grind) (by grind)
      (fun t i j => z t ⟨by grind,by grind⟩)
    have := p.increment hc (show 0≤b-e by grind) (show b-e≤b by grind) bl
      (fun t i j => z t ⟨by grind,by grind⟩)
    grind
  have := p.increment hc ha ab bl (fun t i j => z t ⟨by grind,by grind⟩)
  have := mul_le_mul_of_nonneg_right (show b-a≤2*e by grind) (le_of_lt hk)
  grind

structure Trace (w : R → R) (L K r : R) (f g : R → R) where
  d : Segment w L K
  rp : 0≤r
  edge : Edge w L r 0 f g
  origin : f 0=1
  endpt : g L=0
namespace Trace
variable (p : Trace w L K r f g)
include p
theorem positive (h : Inside L x) : 0≤f x :=
  p.edge.nonnegative p.d.speed p.rp p.endpt (by rw [p.origin];grind) h
theorem inc (ha : 0≤a) (ab : a≤b) (bl : b≤L) : g a≤g b := by
  obtain ⟨h,j,v⟩ := p.edge.second
  apply rise p.d.complete j ha ab bl
  intro t i k
  have e : Inside L t := ⟨by grind,by grind⟩
  rw [v t e,show 0+r*f t=r*f t by grind]
  exact mul_nonneg (p.d.nn _ e) (mul_nonneg p.rp (p.positive e))
theorem dec (ha : 0≤a) (ab : a≤b) (bl : b≤L) :
    (b-a)*g a ≤ f b-f a ∧ f b-f a ≤ (b-a)*g b :=
  p.edge.first.increment p.d.complete ha ab bl
    (fun _ i j => ⟨p.inc ha i (by grind),p.inc (by grind) j bl⟩)
theorem neg (h : Inside L x) : g x≤0 := by
  rw [←p.endpt]
  exact p.inc h.1 h.2 (le_refl _)
theorem down (ha : 0≤a) (ab : a≤b) (bl : b≤L) : f b≤f a := by
  have := (p.dec ha ab bl).2
  have := mul_nonneg (show 0≤b-a by grind) (show 0≤ -g b by have := p.neg (x:=b) ⟨by grind,bl⟩;grind)
  grind
end Trace
#print axioms riseOpen
end Barrier
end Correct
