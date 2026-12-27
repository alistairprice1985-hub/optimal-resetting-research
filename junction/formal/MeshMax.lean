import MeshGram
import MeshGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Cells
variable {X Y : Test L}
theorem point (hc : CompleteUnit R) (v : Pr L X.val Y.val)
    (l : 0≤a) (u : a<b) (r : b≤L) :
    ∃ x, a≤x ∧ x≤b ∧ ∀ t, a≤t → t≤b → (X.val t)^2 ≤ (X.val x)^2 := by
  have z := ((v.product v hc).scale hc (-1)).shift (c:=b-a) hc l (by grind)
  obtain ⟨x,⟨i,j⟩,g⟩ := Arbor.attain z hc (by grind)
  refine ⟨a+x,by grind,by grind,?_⟩
  intro t h k
  have e := g (t-a) ⟨by grind,by grind⟩
  rw [show a+(t-a)=t by grind] at e
  grind

theorem energy (hc : CompleteUnit R) (v : Pr L X.val Y.val) (sq : s^2=K)
    (l : 0≤a) (i : a≤x) (j : x≤b) (r : b≤L) (c d : R) :
    0 ≤ c^2*dot (fun _ => K) a b Y Y - 2*c*d*(s*X.val x-s*X.val a)+d^2*(b-a) := by
  have g := jd hc (regularC K) Y Y
  have y := ((g.scale hc (c^2)).minus (v.scale hc (2*c*d*s)) hc).plus
    ((Pr.ident hc).scale hc (d^2)) hc
  have e := rise hc y l i (le_trans j r) (by
    intro t _ _
    have := sq_nonneg (a:=c*s*Y.val t-d)
    unfold mult
    rw [←sq]; grind)
  have m := rise hc g (le_trans l i) j r (by
    intro t _ _
    unfold mult
    rw [←sq]
    have := sq_nonneg (a:=s*Y.val t)
    grind)
  have := mul_le_mul_of_nonneg_left m (sq_nonneg (a:=c))
  have := mul_le_mul_of_nonneg_left j (sq_nonneg (a:=d))
  unfold dot
  grind
end Cells

namespace Segment
variable (p : Segment w L K) {X Y : Test L}
theorem cellTest (v : Pr L X.val Y.val) (sq : s^2=K)
    (l : 0≤a) (u : a<b) (r : b≤L) :
    ∃ z, dot w a b X X ≤ p.densityMass a b*z^2 ∧
      ∀ c d, 0≤c^2*dot (fun _ => K) a b Y Y-2*c*d*(z-s*X.val a)+d^2*(b-a) := by
  have hc := p.complete
  obtain ⟨x,i,j,z⟩ := Cells.point hc v l u r
  refine ⟨s*X.val x,?_,Cells.energy hc v sq l i j r⟩
  have t := (jd hc p.speed.variation X X).compare
    ((Pr.primitive p.speed.variation hc).scale hc ((X.val x)^2)) hc l (le_of_lt u) r (by
      intro y h k
      have := mul_le_mul_of_nonneg_left (z _ h k) (p.nn _ ⟨le_trans l h,le_trans k r⟩)
      unfold mult; grind)
  unfold dot
  rw [Spec.timesSq,sq,show ∀ a b : R, a*(K*b)=K*a*b by intro a b; grind,p.massScale]
  grind
#print axioms cellTest
end Segment

end Short.RI
