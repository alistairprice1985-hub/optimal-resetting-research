import CorrectLayers
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol GreenArm
namespace Cell
variable {K L m k a b u v d x y e q : R} {w : R → R}
theorem shortForm {s : Segment (layer a L K) L K} (p : Solver s) (cut : L=4*a) :
    p.model.mass=a+3*(K*a) ∧
    3*p.model.loss 0=a*(a^2+9*a*(K*a)+54*(K*a)^2) ∧
    15*p.model.energy 0=a^2*(2*a^3+30*a^2*(K*a)+315*a*(K*a)^2+1701*(K*a)^3) := by
  have := s.len
  obtain ⟨u,v,x,y,m,i,j,e,_,q,r⟩ := layers p (by grind) (by grind) (le_refl _)
  have h : p.model.mass=a+3*(K*a) := by grind
  rw [h,show u=3*(K*a) by grind,show v=0 by grind,show L-a=3*a by grind,show L-L=0 by grind] at q r
  rw [h,show u=3*(K*a) by grind] at e
  refine ⟨h,?_,?_⟩
  · unfold quad at q;grind
  unfold fifth at r
  have z : 2*x=a*(a+6*(K*a)) := by grind
  have b := congrArg (fun w => 3*(K*a)*15*w^2) z
  have d := congrArg (fun w => 3*(K*a)*20*(3*a)*w*(3*(K*a))) z
  dsimp only at b d
  grind

theorem longForm {s : Segment (layer a (a+d) K) L K} (p : Solver s) (ha : 0≤a) (hd : 0≤d)
    (fit : a+d≤L) :
    p.model.mass=L+(K-1)*d ∧
    3*p.model.loss 0=(3*a+d)*((K-1)*d)^2+
      (K-1)*d*(6*a*L-3*a^2+3*d*(L-a)-d^2)+L^3 := by
  obtain ⟨u,v,_,_,m,i,j,_,_,q,_⟩ := layers p ha (by grind) fit
  rw [m,i,j] at q
  unfold quad at q
  exact ⟨by grind,by grind⟩
#print axioms shortForm
#print axioms longForm
end Cell
end Correct
