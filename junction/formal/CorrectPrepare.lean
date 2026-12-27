import CorrectBudget
import CorrectStudy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Study
variable (a : Study R)
theorem selected : ∃ (η : R) (σ : Nat → Nat), Cofinal σ ∧ 1≤4*η ∧
    Lim (fun i => (a.a (σ i)).eta) η := by
  obtain ⟨m,h⟩ := divide (show (0:R)<2 by grind) 1
  obtain ⟨η,σ,k,t⟩ := compact a.hc (fun i => (a.f i).ep) a.eLim
    (fun i => le_trans (le_of_lt (mul_pos (a.f i).bp (a.f i).cp)) (a.a i).etaBounds.1)
    zero_lt_one (Late.all fun i => (a.a i).etaBounds.2)
  have := ((a.product h).pick k).le t (Late.all (fun i => (a.a (σ i)).etaBounds.1))
  exact ⟨η,σ,k,by have := congrArg (fun y => y*y) h;dsimp only at this;grind,t⟩

theorem prepare {d : R} (p : 0<d) :
    ∃ (D : R) (u : Nat → R), 6*D=1 ∧ Lim u D ∧ Late (fun i => (a.a i).Ready d (u i)) := by
  obtain ⟨m,h⟩ := divide (show (0:R)<2 by grind) 1
  obtain ⟨t,l⟩ := divide (show (0:R)<3 by grind) 1
  have e : 6*(t*m)=1 := by rw [show 6*(t*m)=3*t*(2*m) by grind,l,h];grind
  have m2 : 4*(m*m)=1 := by rw [show 4*(m*m)=(2*m)*(2*m) by grind,h];grind
  let u := fun i => t*((a.f i).b-24*((a.a i).p-(a.a i).A 1))
  have j := a.moments.2.sub a.moments.1
  have v : Lim u (t*m) :=
    ((Lim.const t).mul ((a.mid h).sub ((Lim.const 24).mul j))).congr (fun _ => rfl) (by grind)
  refine ⟨t*m,u,e,v,?_⟩
  have r := ((Lim.const 8).mul (a.product h)).low (show 1<8*(m*m) by grind)
  have b := ((Lim.const 4).mul a.mass).low (show 1<4*a.ℓ by have := a.root;have := a.xi;grind)
  have y := a.moments.2.up (show a.α<1 by have := a.alpha;grind)
  have x := a.eLim.sq.sq.up (show ((0:R)^2)^2<d by grind)
  have k := j.up (show a.α-a.α<d by grind)
  have s := ((Lim.const 12).mul v).low (show 1<12*(t*m) by grind)
  apply (((r.and b).and (y.and x)).and (k.and s)).imp
  intro i z
  have eq : 3*u i=(a.f i).b-24*((a.a i).p-(a.a i).A 1) := by
    unfold u;rw [←Semiring.mul_assoc,l,Semiring.one_mul]
  unfold View.Ready
  grind
#print axioms prepare
#print axioms selected
end Study
end Correct
