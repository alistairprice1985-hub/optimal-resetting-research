import CoexistContinuous
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Second divided differences at rate zero. v and d are functions of
band position. The Taylor coefficient of order two is sec y 0. -/
structure Series (R : Type) where
  v : R → R
  d : R → R
  sec : R → R → R

namespace Series
def gap (a : Series R) (y r : R) := a.d y+r*a.sec y r
def atR (a : Series R) (y r : R) := a.v y+r*a.gap y r
def const (k : R) : Series R := ⟨fun _ => k,fun _ => 0,fun _ _ => 0⟩
def rate : Series R := ⟨fun _ => 0,fun _ => 1,fun _ _ => 0⟩
def add (a b : Series R) : Series R :=
  ⟨fun y => a.v y+b.v y,fun y => a.d y+b.d y,fun y r => a.sec y r+b.sec y r⟩
def mul (a b : Series R) : Series R :=
  ⟨fun y => a.v y*b.v y,fun y => a.d y*b.v y+a.v y*b.d y,
   fun y r => a.sec y r*b.atR y r+a.d y*b.d y+(a.v y+r*a.d y)*b.sec y r⟩

structure Good (Y : R) (a : Series R) : Prop where
  v : Cont Y (fun y _ => a.v y)
  d : Cont Y (fun y _ => a.d y)
  sec : Cont Y a.sec

variable {a b : Series R} {Y L : R}

theorem gap_zero (a : Series R) (y : R) : a.gap y 0 = a.d y := by unfold gap; grind
theorem at_zero (a : Series R) (y : R) : a.atR y 0 = a.v y := by unfold atR; grind
theorem at_const (c y r : R) : (const c).atR y r = c := by simp only [const,atR,gap]; grind
theorem at_rate (y r : R) : rate.atR y r = r := by simp only [rate,atR,gap]; grind
theorem at_add (a b : Series R) (y r : R) : (a.add b).atR y r = a.atR y r + b.atR y r := by
  simp only [atR,gap,add]; grind
theorem at_mul (a b : Series R) (y r : R) : (a.mul b).atR y r = a.atR y r * b.atR y r := by
  simp only [atR,gap,mul]; grind

theorem Good.const (c : R) : Good Y (Series.const c) :=
  ⟨Cont.const _,Cont.const _,Cont.const _⟩
theorem Good.rate : Good Y Series.rate := ⟨Cont.const _,Cont.const _,Cont.const _⟩
theorem Good.gap (h : Good Y a) : Cont Y a.gap := h.d.add (Cont.rate.mul h.sec)
theorem Good.value (h : Good Y a) : Cont Y a.atR := h.v.add (Cont.rate.mul h.gap)
theorem Good.add (h : Good Y a) (k : Good Y b) : Good Y (a.add b) :=
  ⟨h.v.add k.v,h.d.add k.d,h.sec.add k.sec⟩
theorem Good.mul (h : Good Y a) (k : Good Y b) : Good Y (a.mul b) :=
  ⟨h.v.mul k.v,(h.d.mul k.v).add (h.v.mul k.d),
    ((h.sec.mul k.value).add (h.d.mul k.d)).add ((h.v.add (Cont.rate.mul h.d)).mul k.sec)⟩

theorem Good.upward (h : Good Y a) (lp : 0 < L) {y : R} (hy : Inside Y y)
    (nn : ∀ r, Inside L r → 0 ≤ a.gap y r)
    (curvature : a.d y = 0 → a.sec y 0 < 0) : 0 < a.d y := by
  have z : Inside L 0 := ⟨le_refl _,le_of_lt lp⟩
  have nz := nn 0 z
  rw [gap_zero] at nz
  by_cases d : a.d y = 0
  · have g := curvature d
    obtain ⟨k,kp,t⟩ := h.sec.stable L y 0 hy z (by grind)
    obtain ⟨r,rp,rk,rl⟩ := smaller kp lp
    have ri : Inside L r := ⟨le_of_lt rp,le_of_lt rl⟩
    have j := (t y r hy ri (by grind) (by grind) (by grind) (by grind)).2 g
    have w := mul_neg_of_pos_of_neg rp j
    have e := nn r ri
    rw [Series.gap,d] at e
    grind
  grind

/-- A usable transition theorem. Secant compactness replaces a separate
proof of uniform exclusion of small positive competing rates. -/
theorem transition (hc : CompleteUnit R) (yp : 0 < Y) (lp : 0 < L) (h : Good Y a)
    (starts : 0 < a.d 0) (strict : ∀ r, 0 < r → a.v 0 < a.atR 0 r)
    (ends : a.d Y < 0)
    (curvature : ∀ y, Inside Y y → a.d y = 0 → a.sec y 0 < 0)
    (far : ∀ y, Inside Y y → ∀ r, L < r → a.v y ≤ a.atR y r) :
    ∃ y, 0 < y ∧ y < Y ∧ 0 < a.d y ∧
      (∀ r, 0 ≤ r → a.atR y 0 ≤ a.atR y r) ∧
      ∃ r, 0 < r ∧ a.atR y r = a.atR y 0 := by
  have beginPos : ∀ r, Inside L r → 0 < a.gap 0 r := by
    intro r hr
    by_cases eq : r = 0
    · rw [eq,gap_zero]; exact starts
    have rp : 0 < r := by have := hr.1; grind
    have e := strict r rp
    unfold atR at e
    apply (mul_lt_mul_iff_of_pos_left rp).mp
    grind
  obtain ⟨y,ya,yb,nn,r,hr,zero⟩ := crossing hc yp lp (h.gap.stable L) beginPos
    (by rw [gap_zero]; exact ends)
  have hy : Inside Y y := ⟨le_of_lt ya,le_of_lt yb⟩
  have inc := h.upward lp hy nn (curvature y hy)
  refine ⟨y,ya,yb,inc,?_,r,?_,?_⟩
  · intro s hs
    rw [at_zero]
    by_cases v : L < s
    · exact far y hy s v
    have := mul_nonneg hs (nn s ⟨hs,by grind⟩)
    unfold atR; grind
  · have := hr.1
    have := gap_zero a y
    grind
  · rw [at_zero,atR,zero]; grind
#print axioms transition
end Series
end Coexist
