import CorrectShort
import CorrectPath
import CorrectCross
import CorrectTilt
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
variable {X W φ P : R → Jet R} {ν x : R}

/-- X has absorbed the positive scale 1/(k b_path), and P is scaled
likewise with the necessary constant subtracted. No upper bounds on path
Taylor coefficients beyond the first logarithmic slope of W. -/
structure Physical (T G Y P X W φ : R → Jet R) (B b h p ν d D : R) : Prop where
  xf : PathFactor X
  wf : PathFactor W
  yf : PathFactor Y
  positive : ∀ r, 0 ≤ r → 0 ≤ (P r).d ∧ 0 ≤ (P r).dd
  arm : ShortArm φ p
  leg : ∀ r, 0 ≤ r → T r=YLow.add (P r) (times (X r) (φ r))
  pair : ∀ r, 0 ≤ r → G r=times (W r) (φ r)
  w0 : (W 0).v=1
  y0 : (Y 0).v=1
  excess : p-(W 0).d=h
  hp : 0 < h
  vp : 0 < ν
  bp : 0 < B
  dp : 0 < d
  size : ν*(1+p*b) ≤ 1
  path : D ≤ (X 0).d-p*(X 0).v
  min : d ≤ ν^2*D
  quad : ∀ r, 0 ≤ r → r ≤ b → 2*d ≤ ν*(W r).dd
  small : d+b*h+B*p ≤ ν^2

structure Control (T G : R → Jet R) (r x h ν d D : R) : Prop where
  t0 : ν^2*D ≤ (T r).d
  t1 : 0 ≤ (T r).dd+2*x*(T r).d
  g0 : ν ≤ (G r).v
  g1 : -h ≤ (G r).d
  g2 : 2*d ≤ (G r).dd+2*x*(G r).d

namespace Physical
variable (f : Physical T G Y P X W φ B b h p ν d D)
include f

theorem detail (hc : CompleteUnit R) (l : 0 ≤ r) (u : r ≤ b) :
    ∃ x, 0 ≤ x ∧ x ≤ p ∧ ν ≤ 1-r*x ∧ Control T G r x h ν d D := by
  obtain ⟨a,e,x,i,j,k,w,q,t⟩ := f.arm.bounds hc l u f.vp f.size
  have v := f.vp
  have pp := le_of_lt f.arm.hp
  have wn := (f.wf.signs r l).1
  have wc := (f.wf.signs r l).2.2
  have xp := (f.xf.signs r l).1
  have xc := (f.xf.signs r l).2.2
  obtain ⟨m,n⟩ := f.positive r l
  have dp : 0 ≤ D := by
    have := f.min
    have := f.dp
    apply (mul_le_mul_iff_of_pos_left (show 0 < ν^2 by have := mul_pos v v; grind)).mp
    grind
  refine ⟨x,i,j,k,?_,?_,?_,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left u (mul_nonneg (le_of_lt v) pp)
    have := f.size
    have z := xrise hc f.xf l pp t w v a (by grind) dp f.path
    rw [f.leg r l]; simp only [YLow.add]; grind
  · have := mul_nonneg xc (show 0 ≤ (φ r).v by grind)
    have := pairDD w q xp
    have := mul_nonneg i m
    rw [f.leg r l]; simp only [YLow.add]; grind
  · have g := floorPath hc f.wf l
    rw [f.w0] at g
    have := mul_le_mul_of_nonneg_right g (show 0 ≤ (φ r).v by grind)
    rw [f.pair r l]; simp only [times]; grind
  · rw [f.pair r l]
    apply grise hc f.wf l pp t w (by grind) e (le_of_lt f.hp)
    rw [f.w0]
    have := f.excess
    grind
  rw [f.pair r l]
  have := mul_le_mul_of_nonneg_right a wc
  have := f.quad r l u
  have := pairDD w q wn
  grind

theorem consequences (hc : CompleteUnit R) (l : 0 ≤ r) (u : r ≤ b) :
    d ≤ (T r).d ∧ -2*p*(T r).d ≤ (T r).dd ∧
    2*d^2 ≤ 2*num1 G Y B r*(T r).d+num G Y B r*(T r).dd := by
  obtain ⟨x,i,j,k,o⟩ := f.detail hc l u
  have a := le_trans f.min o.t0
  have v := f.dp
  have t := o.t1
  have m := mul_le_mul_of_nonneg_right j (show 0 ≤ (T r).d by grind)
  refine ⟨a,by grind,?_⟩
  have y := remainder hc f.yf l
  rw [f.y0] at y
  have b₀ := le_of_lt f.bp
  exact mixed l b₀ (f.yf.signs r l).1 (le_trans (le_of_lt f.vp) o.g0)
    v a t (numUpper l u b₀ y (f.yf.signs r l).2.1 i j k f.vp o.g0 o.g1 (le_of_lt f.hp) f.small)

theorem bounds (hc : CompleteUnit R) (cp : 1 ≤ C) (cap : 2 ≤ d*C) (init : B ≤ C*σ*d) :
    Bounds T G Y B b h C d σ := by
  have p := f.dp
  have t := sq_nonneg (a:=d)
  refine ⟨cp,p,f.hp,init,fun r l u => le_trans (le_of_lt p) (f.consequences hc l u).1,?_,?_,?_⟩
  · intro r i j
    have l := le_of_lt i
    obtain ⟨x,w,_,u,c⟩ := f.detail hc l (le_of_lt j)
    exact numFloor l (le_of_lt f.bp) (f.yf.signs r l).2.2 w (le_trans (le_of_lt f.vp) u)
      c.g1 (le_of_lt f.hp) c.g2 cap
  · intro r l u
    have := (f.consequences hc (le_of_lt l) (le_of_lt u)).2.2
    grind
  intro r l u _
  have q := (f.consequences hc (le_of_lt l) (le_of_lt u)).2.2
  have := mul_le_mul_of_nonneg_right cp (le_trans (show 0 ≤ 2*d^2 by grind) q)
  grind

theorem tilt (hc : CompleteUnit R) (small : 4*p*b ≤ 1) :
    Tilt T b (2*p) (ν^2*D) := by
  have := f.arm.hp
  have := f.dp
  have := f.min
  refine ⟨by grind,by grind,by grind,?_,?_⟩
  · intro r l u
    obtain ⟨_,_,_,_,g⟩ := f.detail hc l u
    exact g.t0
  intro r l u
  have := (f.consequences hc l u).2.1
  grind

#print axioms bounds
#print axioms tilt
end Physical
end Correct
