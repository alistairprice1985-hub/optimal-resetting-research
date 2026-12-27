import CorrectPiece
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
theorem ends {s : Segment w L K} (p : Solver s) :
    U s 0=p.model.mass ∧ U s L=0 ∧ G s 0=0 ∧ B s 0=0 ∧ F s 0=0 ∧
    B s L=p.model.loss 0 ∧ F s L=p.model.energy 0 := by
  refine ⟨?_,s.tailR _,s.greenL _,jzero s.complete (regularC 1) (le_of_lt s.len) _ _,
    jzero s.complete s.speed.variation (le_of_lt s.len) _ _,?_,(identity p).symm⟩
  · rw [p.atZero,U,s.tailL,massIdentity];rfl
  change s.B one one=s.B (p.f 0) (p.f 0)
  rw [p.f0]

theorem layers {s : Segment (layer a b K) L K} (p : Solver s)
    (ha : 0≤a) (ab : a≤b) (bl : b≤L) :
    ∃ u v x y, p.model.mass=L+(K-1)*(b-a) ∧ u=K*(b-a)+(L-b) ∧ v=L-b ∧
    2*x=a*(p.model.mass+u) ∧ 2*(y-x)=(b-a)*(u+v) ∧
    3*p.model.loss 0=quad a p.model.mass u+quad (b-a) u v+quad (L-b) v 0 ∧
    60*p.model.energy 0=fifth a p.model.mass u 0+fifth (b-a) u v x+fifth (L-b) v 0 y := by
  have hk : 0<K := s.bound
  obtain ⟨u0,uL,g0,b0,f0,bL,fL⟩ := ends p
  obtain ⟨e,i,j,l⟩ := piece s (le_refl _) ha (le_trans ab bl) zero_lt_one
    (by intro x _ h;unfold layer stepAt;grind)
  obtain ⟨r,t,z,h⟩ := piece s ha ab bl hk
    (by intro x _ _;unfold layer stepAt;grind)
  obtain ⟨q,_,m,n⟩ := piece s (le_trans ha ab) bl (le_refl _) zero_lt_one
    (by intro x _ _;unfold layer stepAt;grind)
  rw [u0] at e i j l
  rw [uL] at q m n
  rw [g0] at l i
  rw [show a-0=a by grind] at j l
  exact ⟨U s a,U s b,G s a,G s b,by grind,by grind,by grind,by grind,t,by grind,by grind⟩
#print axioms layers
end Cell
end Correct
