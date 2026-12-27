import AsymRevTree
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {y r : R} (d : Model w z)
variable (e : Witness w H z) (a : Test w z)
variable (t : ∀ y r, 0 ≤ r → w.c+r*(w.c*w.J) ≤ d.T.atR y r)
include e a t

theorem strict (i : Inside z.Y y) (hr : 0 < r) (b : d.q y ≤ z.n*z.t+1/z.n) :
    (total d).v y < (total d).atR y r := by
  have h := le_of_lt hr
  obtain ⟨lo,si,wi,up,vp⟩ := base d e a i h (t y r h)
  obtain ⟨f,g⟩ := firstBound e a b
  have s := jensen (d.su y i r h) h (le_of_lt (spPos e))
  have l : d.q y*(1+r*z.p) ≤ w.c*w.b*z.m*(1+r*w.A) := by
    have := mul_le_mul_of_nonneg_left (le_of_lt f) h
    grind
  have u : d.q y ≤ d.W.atR y r*d.U.atR y r := by
    have := mul_nonneg h (le_of_lt (spPos e))
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1+r*z.p by grind)).mp
    have := mul_le_mul_of_nonneg_left s wi
    have := mul_le_mul_of_nonneg_right (d.path y i r h).2.2.2 (le_of_lt e.m)
    grind
  have j : 1+r*d.q y ≤ d.S.atR y r+r*d.W.atR y r*d.U.atR y r := by
    have := mul_le_mul_of_nonneg_left u h
    grind
  have := jensen (d.sv y i r h) h (d.qnonnegative e i)
  have := mul_le_mul_of_nonneg_right j vp
  have := mul_pos hr (frac (show (0:R)<24 by grind))
  have := (d.path y i r h).1
  rw [(jet d i).1,equation,mean,initial]
  grind

theorem high (i : Inside z.Y y) (hr : 24*z.n < r) :
    (total d).v y ≤ (total d).atR y r := by
  have := e.npos
  have u := lower d e a i (show 0 ≤ r by grind) (t y r (by grind))
  have v := mul_lt_mul_of_pos_right hr (frac (show (0:R)<24 by grind))
  have z0 := cancel (1:R) (show (0:R)<24 by grind)
  have := congrArg (· * z.n) z0
  rw [(jet d i).1,initial]
  grind

theorem coexist (hc : CompleteUnit R) : Coexistence z.Y (total d).atR := by
  have iz : Inside z.Y 0 := ⟨le_refl _,le_of_lt e.ypos⟩
  have iy : Inside z.Y z.Y := ⟨le_of_lt e.ypos,le_refl _⟩
  have g : d.q 0 ≤ z.n*z.t+1/z.n := by
    have := (Tail.firstBounds (d.long 0 iz) e iz).2
    grind
  have start : 0 < (total d).d 0 := by
    rw [(jet d iz).2.1]
    exact startSlope e a g
  have endp : (total d).d z.Y < 0 := by
    rw [(jet d iy).2.1]
    exact endSlope e a (Tail.firstBounds (d.long _ iy) e iy).1
  have curv (y : R) (i : Inside z.Y y) (h : (total d).d y = 0) : (total d).sec y 0 < 0 := by
    rw [(jet d i).2.1] at h
    rw [(jet d i).2.2]
    exact down e a (shortSecond e d.short) (Tail.variance (d.long y i) e i) h
  have ip : 0 < 24*z.n := by have := e.npos; grind
  obtain ⟨y,p,q,h,m,r,l,k⟩ := Series.transition hc e.ypos ip (regular d) start
    (fun _ rp => strict d e a t iz rp g) endp curv (fun _ i _ hr => high d e a t i hr)
  exact ⟨y,p,q,⟨_,h,derivative (regular d) ⟨le_of_lt p,le_of_lt q⟩⟩,m,r,l,k⟩
#print axioms coexist
end Asym.Rev
