import CorrectCell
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
noncomputable def U (s : Segment w L K) := (s.tail one).val
noncomputable def G (s : Segment w L K) := (s.green one).val
noncomputable def F (s : Segment w L K) := J w (s.green one) (s.green one)
noncomputable def B (s : Segment w L K) := J (fun _ => (1:R)) (s.tail one) (s.tail one)

theorem piece (s : Segment w L K) (ha : 0≤a) (ab : a≤b) (bl : b≤L) (hk : 0<k)
    (step : ∀ t, a<t → t<b → w t=k) :
    U s a-U s b=k*(b-a) ∧
    2*(G s b-G s a)=(b-a)*(U s a+U s b) ∧
    3*(B s b-B s a)=quad (b-a) (U s a) (U s b) ∧
    60*(F s b-F s a)=fifth (b-a) (U s a) (U s b) (G s a) := by
  have hc := s.complete
  have t : Pr L (U s) (fun x => -(w x*1)) := s.tailD one
  have g : Pr L (G s) (U s) := s.greenD one
  have r : Pr L (B s) (fun x => 1*U s x*U s x) := jd hc (regularC 1) _ _
  have f : Pr L (F s) (fun x => w x*G s x*G s x) := jd hc s.speed.variation _ _
  have u2 := t.product t hc
  have u3 := u2.product t hc
  have u5 := u3.product u2 hc
  have p := (t.plus ((Pr.ident hc).scale hc k) hc).flat hc ha ab bl
    (by intro x i j;rw [step x i j];grind)
  have v : U s a-U s b=k*(b-a) := by grind
  refine ⟨v,adjust hk v ?_ ?_ ?_⟩
  · have := ((g.scale hc (2*k)).plus u2 hc).flat hc ha ab bl
      (by intro x i j;simp only [flux,step x i j];grind)
    grind
  · have := ((r.scale hc (3*k)).plus u3 hc).flat hc ha ab bl
      (by intro x i j;simp only [flux,step x i j];grind)
    grind
  have v1 := (t.product (g.product g hc) hc).scale hc (15*k^2)
  have v2 := (u3.product g hc).scale hc (10*k)
  have v3 := u5.scale hc 2
  have := ((((f.scale hc (15*k^2)).plus v1 hc).plus v2 hc).plus v3 hc).flat hc ha ab bl
    (by intro x i j;simp only [flux,step x i j];grind)
  unfold poly
  grind
#print axioms piece
end Cell
end Correct
