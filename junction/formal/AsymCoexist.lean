import AsymTree
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
theorem coexist (hc : CompleteUnit R) (e : Witness w H z) (d : Model w z) :
    Coexistence z.Y d.total.atR := by
  have iz : Inside z.Y 0 := ⟨le_refl _,le_of_lt e.ypos⟩
  have iy : Inside z.Y z.Y := ⟨le_of_lt e.ypos,le_refl _⟩
  have g : d.q 0 ≤ z.n*z.t+1/z.n := by
    have := (Tail.firstBounds (d.long 0 iz) e iz).2
    grind
  have start : 0 < d.total.d 0 := by
    rw [(d.jet iz).2.1]
    exact startSlope e g
  have endp : d.total.d z.Y < 0 := by
    rw [(d.jet iy).2.1]
    exact endSlope e (Tail.firstBounds (d.long _ iy) e iy).1
  have strict (r : R) (p : 0 < r) : d.total.v 0 < d.total.atR 0 r := by
    rw [(d.jet iz).1]
    exact (d.transfer e iz (le_of_lt p)).start e p (d.qnonnegative e iz) g (d.sv _ iz _ (le_of_lt p))
  have curv (y : R) (i : Inside z.Y y) (a : d.total.d y = 0) : d.total.sec y 0 < 0 := by
    rw [(d.jet i).2.1] at a
    rw [(d.jet i).2.2]
    exact down e (shortSecond e d.short) (Tail.variance (d.long y i) e i) a
  have ip : 0 < 24*initial w z := by
    have := e.m
    have := halfPos (R:=R)
    have := mul_pos w.hc e.npos
    unfold initial
    grind
  obtain ⟨y,p,q,h,m,r,l,k⟩ := Series.transition hc e.ypos ip d.regular start strict endp curv
    (fun _ i _ hr => d.high e i hr)
  exact ⟨y,p,q,⟨_,h,derivative d.regular ⟨le_of_lt p,le_of_lt q⟩⟩,m,r,l,k⟩


#print axioms coexist
end Asym
