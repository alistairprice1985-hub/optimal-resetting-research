import LaunchFixedMultiplicity
import RealContactBudget
noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Optical.Taper Junction Filter Topology

/-- One interval per prescribed total multiplicity. Both the interval and the
    optimal level are chosen before the nodes or their repetitions. -/
theorem allFixedOrders (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (big:10^54<(b*c)^3*psi K L₁ L₂) :
    ∃M:ℕ,1≤M ∧ (b*c)^3*psi K L₁ L₂≤10^54*(M:ℝ) ∧
    ∀m:ℕ,1≤m → m≤M →
    ∃x y Z B t:ℝ,0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 0<t ∧
      2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
    ∀s:List ℝ,s.length=m → (∀r∈s,x<r ∧ r<y) →
    AtFixedOrder UnitNearVertex K L₁ L₂ b c Z B t x y s ∧
    ∀N:ℕ,AtFixedOrder (JetNearVertex N) K L₁ L₂ b c Z B t x y s:=by
  obtain ⟨M,p,z,V⟩:=Contacts.orderedBudget kp bp cp unit l r big
  refine ⟨M,p,z,?_⟩
  intro m i u
  obtain ⟨x,y,Z,B,t,px,xy,pz,pB,pt,q,a⟩:=V m i u
  refine ⟨x,y,Z,B,t,px,xy,pz,pB,pt,q,?_⟩
  intro s v ins
  constructor
  · exact realizeFixedOrder smoothForm (fun _=>nearVertex) pz pB pt px ins (a s v ins _)
  intro N
  exact realizeFixedOrder (Boundary.jets ℝ (N+1)) (fun _ z=>(jetAtVertex z).1)
    pz pB pt px ins (a s v ins _)
#print axioms allFixedOrders

end RealRestart.Launch

