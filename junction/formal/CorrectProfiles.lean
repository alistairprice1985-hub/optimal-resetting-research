import CorrectCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
namespace Stripe
variable {t : Tip R} (a : Stripe t)
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R}
variable (f : PathParts b c k P S Y U W A)
include f
/-- One profile statement covers both scales, also the moving-rate case. The
positive-scale variable is z=r/ε and the inverse root variable x=ε/√r. -/
theorem profile {x : Nat → R} {V D J : R} (s : Run u (A 1) H X Q)
    (w : ∀ i, Stripe (u i)) (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) D) (xp : ∀ i, 0<x i) (xl : Lim x J)
    (rp : ∀ i, 0<r i) (eq : ∀ i, (x i)^2*r i=(u i).e^2)
    (rz : ∀ i, r i=(u i).e*z i) (zl : Lim z Z) (vanish : D*J^2=0) :
    Lim (fun i => (w i).cost b c P S Y U (r i))
      (V*Z*(Raw.unit b c*((S 0).d-A 1*(S 0).v))+
        ((Q-(A 1)^2+A 2)*Z^2-H*Z)+Raw.unit b c*(3*X)⁻¹*k*J^2-V⁻¹*J) := by
  have rl : Lim r 0 := (s.el.mul zl).congr (fun i => (rz i).symm) (by grind)
  have hc := (u 0).seg.complete
  obtain ⟨g,gl,j⟩ := s.gain hc f.power f.gives f.one rfl rp rl rz zl
  obtain ⟨m,ml,o⟩ := s.shift b c f.pp.toCurve f.xp.toCurve rp rl
  obtain ⟨a,al,e⟩ := s.scaledLoad b c k
  have h := law w s.el v vp d xp xl rp rl eq vanish
  have y := Profile.continuity (scaleC k⁻¹ f.yp.toCurve).diff (fun i => le_of_lt (rp i)) rl
  have p : (scale k⁻¹ Y 0).v=1 := by
    simp only [scale,times,fixed,f.y0]
    exact Field.inv_mul_cancel (by have := f.kp;grind)
  have l := (gl.add ((al.mul y).mul xl.sq)).mul ((Lim.const 1).add (s.el.sq.mul h))
  apply ((((v.mul zl).mul ml).add l).add h).replace
  · exact o.imp fun i c => ((w i).rearrange f (le_of_lt (rp i)) (eq i) (rz i)
      (j i) c (e i)).symm
  rw [p];grind
#print axioms profile
end Stripe
end Tip
end Correct
