import LaunchLocalDesign
import LaunchDesign

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
open Junction Optical.Taper Filter Topology

variable {b c r t K x y X B Z : ℝ} {n m : ℕ}
set_option maxHeartbeats 1600000

/-- Exact nonglobal minima within an interval, positive second derivatives,
and zero uniquely optimal on the full half-line. -/
def LocalContacts (b c K X Z B t x y : ℝ) (s : List ℝ) :=
  ∃ w v, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ (g : Medium flat w v b c X X K), ∃π Y, Runs g π Y ∧
      (∀r:ℝ,0<r → reported g π Y 0 < reported g π Y r) ∧
      (∀r:ℝ,x<r → r<y → B≤Z*reported g π Y r ∧ (B=Z*reported g π Y r ↔ r∈s)) ∧
      (∀r∈s,StrictAt (reported g π Y) r ∧
        HasDerivAt (reported g π Y) 0 r ∧ 0<deriv (deriv (reported g π Y)) r) ∧
      Depth.Control Z B t x y s (reported g π Y)

/-- The interval and common local level are chosen before the list.
Every list of the specified size is permitted, with no separation condition. -/
theorem localPrescription (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (xp:0<X) (x1:X≤1) (low:10^96*X<(b*c)^4)
    (big:10^210<K*(b*c)^2*X^2) :
    ∃m:ℕ,1≤m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧
      ∃ x y Z B t:ℝ,0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 0<t ∧
        2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
        ∀ s : List ℝ, s.length=m → s.Nodup → (∀r∈s,x<r ∧ r<y) →
          LocalContacts b c K X Z B t x y s:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨m,i,j,x,y,Z,B,t,px,xy,zp,_,pb,pt,_,_,width,h⟩:=
    deepZeroDesign kp bp cp unit xp x1 low big
  refine ⟨m,i,j,x,y,Z,B,t,px,xy,zp,pb,pt,width,?_⟩
  intro s len nd pts
  obtain ⟨w,v,l,k,g,zero,floor,curv,ctrl⟩:=(h s len pts smoothForm).regular zp pb pt px nd pts
  obtain ⟨π,Y,o⟩:=existsRuns g
  refine ⟨w,v,nearVertex l,nearVertex k,g,π,Y,o,?_,?_,?_,?_⟩
  · intro r hr
    rw [o.eq (mem_Ici.mpr (le_refl (0:ℝ))),o.eq hr.le]
    exact zero _ hr
  · intro r u v
    rw [o.eq (px.trans u).le]
    exact floor r u v
  · intro r u
    obtain ⟨p,d,z⟩:=regularMinimum curv u
    have e : physicalMean g complete =ᶠ[𝓝 r] reported g π Y :=
      eventuallyEq_of_mem (Ici_mem_nhds p) o.eq.symm
    have w:=(strictFloor zp px u (pts r u).1 (pts r u).2 floor).1
    exact ⟨strictPoint o.eq.symm w,d.congr_of_eventuallyEq e.symm,z.trans_eq e.deriv.deriv_eq⟩
  intro r u v
  rw [o.eq (px.trans u).le]
  exact ctrl _ u v

#print axioms localPrescription

end RealRestart.Launch

