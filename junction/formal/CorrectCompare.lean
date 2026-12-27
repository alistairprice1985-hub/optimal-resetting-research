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
namespace Picture
variable (m : Picture J Z T G Y a b y B)
include m

theorem jLower (hc : CompleteUnit R) (q : Tilt T b p D) :
    y*b*(G b).v ≤ (J b).v := by
  have bp := le_trans m.lo (le_of_lt m.lt)
  have t := (m.tInc hc q (le_refl _) bp (le_refl _)).2
  rw [m.t0] at t
  have j := le_trans (le_of_lt (m.zp b bp)) (m.contacts.major b bp (le_refl _))
  have := mul_nonneg j (mul_nonneg (le_of_lt m.yp) t)
  have := mul_nonneg (mul_nonneg (le_of_lt m.yp) (le_of_lt m.bp))
    (show 0 ≤ (Y b).v by have := m.yp1 hc bp (le_refl _); grind)
  have e := (m.dp b bp (le_refl _)).2
  unfold den num at e
  grind

theorem difference (hc : CompleteUnit R) (q : Tilt T b p D) (l : 0 < s) (u : s < b) :
    (b*(J s).v-s*(J b).v)*den T y s ≤
      b*y*(s*((G s).v-(G b).v)+B-y*s*((T b).v-(T s).v)*(G b).v) := by
  have a1 := (m.dp s (le_of_lt l) (le_of_lt u)).2
  have a2 := (m.dp b (le_of_lt (lt_trans l u)) (le_refl _)).2
  have i := congrArg (b * ·) a1
  have j := congrArg (s * ·) a2
  have k := (m.yConvex hc l u).1
  have := mul_le_mul_of_nonneg_left k (le_of_lt (mul_pos m.yp m.bp))
  have := mul_pos (mul_pos m.yp m.bp) l
  have f := (m.tInc hc q (le_of_lt l) (le_of_lt u) (le_refl _)).2
  have := mul_le_mul_of_nonneg_left (m.jLower hc q)
    (mul_nonneg (le_of_lt (mul_pos l m.yp)) (show 0 ≤ (T b).v-(T s).v by grind))
  unfold den num at i j
  unfold den
  grind

theorem originBound (hc : CompleteUnit R) (q : Tilt T b p D) :
    b*(J 0).d-((J b).v-(J 0).v) ≤
      b*y*(1-(G b).v+y*B*(T 0).d-y*(T b).v*(G b).v) := by
  have bp := lt_of_le_of_lt m.lo m.lt
  obtain ⟨s,l,u,_⟩ := smaller bp bp
  have k := (m.yConvex hc l u).2
  have := mul_le_mul_of_nonneg_left k (le_of_lt (mul_pos m.yp m.bp))
  have t := (m.tInc hc q (le_refl _) (le_of_lt bp) (le_refl _)).2
  rw [m.t0] at t
  have := mul_le_mul_of_nonneg_left (m.jLower hc q) (mul_nonneg (le_of_lt m.yp) t)
  have e := (m.dp b (le_of_lt bp) (le_refl _)).2
  unfold den num at e
  rw [m.start,m.originSlope]
  grind

theorem secant (hc : CompleteUnit R) (q : Tilt T b p D) (arm : OnArm l β Z K b)
    (x : R) (xp : 0 < x) (xt : x<t) (bb : b=t*t) (vp : 0 < σ) (eq : K*σ^2=1)
    (ue : t*u=x) :
    σ*x*(1-u)*(1-2*u^2) ≤
      y*((x*x)*((G (x*x)).v-(G b).v)+B-y*(x*x)*((T b).v-(T (x*x)).v)*(G b).v) := by
  have tp := lt_trans xp xt
  have bp := lt_of_le_of_lt m.lo m.lt
  have sp := mul_pos xp xp
  have ss : x*x<b := by have := mul_pos (show 0<t-x by grind) (show 0<t+x by grind); grind
  have a := m.contacts.secantCompare hc arm xp xt bb vp eq
  have i := m.difference hc q sp ss
  have j := mul_le_mul_of_nonneg_right a (le_of_lt (m.dp (x*x) (le_of_lt sp) (le_of_lt ss)).1)
  have h : b*(1-2*u^2) ≤ b*den T y (x*x) := by
    have := (m.tControl hc q sp ss).1
    have k : b*u^2=x*x := by rw [bb,←ue]; grind
    unfold den; grind
  have hl : 0 ≤ 1-u := by apply (mul_le_mul_iff_of_pos_left tp).mp; grind
  have v := mul_le_mul_of_nonneg_left h (mul_nonneg (le_of_lt (mul_pos vp xp)) hl)
  have wu : b*u=t*x := by rw [bb,←ue]; grind
  have := congrArg (fun z => σ*x*z*den T y (x*x)) wu
  apply (mul_le_mul_iff_of_pos_left bp).mp
  grind
#print axioms secant
end Picture
end Correct
