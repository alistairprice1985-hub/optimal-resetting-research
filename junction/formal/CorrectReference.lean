import CorrectCentered
import CorrectCreate
import CorrectZero
import CorrectUniform
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol Tip
namespace Reference
def Realized (e K L δ : R) (endpoint : Bool) :=
  ∃ f : Correct.Tree R, f.e=e ∧ f.K=K ∧ f.M=L ∧ f.L<L ∧ f.front=false ∧ f.b=f.c ∧
    f.density=(fun _ => 1) ∧ 9*K*f.L^2=2+9*e*δ ∧
    (if endpoint then f.a=0 else 0<f.a) ∧
    ∃ x y z, f.L=4*x ∧ 0<y ∧ y<z ∧ z≤L ∧ f.short=layer x f.L K ∧ f.long=layer y z K

variable {N S O H : R → R → R} {P X Y U : R → Jet R} {b L δ a r : R} {endpoint : Bool}
theorem obtainTree (hc : CompleteUnit R)
    {d : Density 1 (fun _ => (1:R))} (bp : 0<b) (bb : b+b=1)
    (p : Path b b (Short.RI.kernel hc d) (Short.RI.kernel hc (regSuffix d (le_of_lt bp) bb)) N S O H)
    (z : Matches b b N S H P X Y U)
    (t : Tip R) (w : Stripe t) (l : w.L=L) (lt : t.L<L) (len : 9*t.K*t.L^2=2+9*t.e*δ)
    (tie : CoMin (raw P Y X U t.m.model.X w.n.model.X) a r)
    (side : if endpoint then a=0 else 0<a) : Realized t.e t.K L δ endpoint := by
  let mean := raw P Y X U t.m.model.X w.n.model.X
  have spatial (v:R)(q:0≤v) : Mean (fun _ =>1) (layer (w.v*t.e) (w.v*t.e+w.t) t.K)
        (layer t.a t.L t.K) b b w.L t.L v (mean v) := by
    have e := solution w.n t.m hc (le_of_lt bp) bp bb p z q
    unfold mean raw val profile
    rw [←Short.swap]
    exact e
  let f : Correct.Tree R := ⟨false,b,b,t.K,t.L,w.L,t.e,4*t.x,a,r,_,_,_,mean,bp,bp,bb,d,t.seg,w.seg,
    fun s h => spatial s h,tie,t.ep,t.ke,by rw [t.cut,t.ax];grind⟩
  exact ⟨f,rfl,rfl,l,lt,rfl,rfl,rfl,len,side,t.a,w.v*t.e,w.v*t.e+w.t,t.cut,mul_pos w.vp t.ep,
    by have := w.tp;grind,by rw [←l];exact w.fits,rfl,rfl⟩
#print axioms obtainTree
end Reference
end Correct
