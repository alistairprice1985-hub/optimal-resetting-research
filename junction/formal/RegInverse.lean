import RegReciprocal
import RegVary
import RegRamp
import InverseArmGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open InverseArm
namespace Solver
variable {d : Segment w L K} (p : Solver d)

noncomputable def Z := reciprocal p.model.X

theorem onArm (b : R) : OnArm (dar d.complete d.mass) d.beta p.Z K b := by
  intro r hr _
  obtain ⟨g,q,l⟩ := p.normalized hr
  have hc := d.complete
  have n := le_of_lt d.massPositive
  have hp (x : R) (hx : Inside d.mass x) := le_of_lt (d.betaBounds hx).1
  refine ⟨g,q,d.massPositive,d.bound,hr,d.betaReg,l.gOK hc,l.qOK hc,
    fun _ k => (d.betaBounds k).2.1,fun _ k => (l.sign _ k).1,fun _ k => (l.sign _ k).2,
    l.finish,fun _ k => l.cum hc k,fun _ k => l.squareQ hc k,
    fun _ k => l.squareG hc d.betaReg k,l.energy hc n d.betaReg,?_,?_⟩
  · intro s hs
    obtain ⟨_,_,a⟩ := p.normalized hs
    exact major hc n hs d.betaReg hp l a
  intro z hz m t s hs
  obtain ⟨_,_,a⟩ := p.normalized hs
  exact testCost hc hs d.betaReg hp l a hz m t

theorem ramp (hr : 0 ≤ r) (ht : 0 < t) (m : t ≤ d.mass) :
    RampTrial (dar d.complete d.mass) d.beta p.Z r t := by
  obtain ⟨_,_,l⟩ := p.normalized hr
  exact rampCost d.complete hr d.betaReg (fun x i => le_of_lt (d.betaBounds i).1) l ht m

theorem curvature (hr : 0 ≤ r) :
    0 < inertia p.Z r ∧ r ≤ 4*K*(inertia p.Z r)^2 ∧
    1 ≤ 2112*(-(p.Z r).dd)*K^2*(inertia p.Z r)^3 := by
  obtain ⟨g,q,l⟩ := p.onArm r r hr (le_refl _)
  have c : Curve p.Z := p.reciprocalCurve
  obtain ⟨h,i,_⟩ := l.intercept c
  refine ⟨h,i,?_⟩
  by_cases a : r=0
  · subst r
    exact l.initialCurvature d.complete c (fun x hx => (d.betaBounds hx).2.2)
      zero_lt_one (p.onArm 1)
  exact l.curvature d.complete c (by grind)

#print axioms onArm
#print axioms ramp
#print axioms curvature
end Solver

end Short.RI
