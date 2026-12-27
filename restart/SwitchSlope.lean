import SwitchCount
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}

variable {p q t : P R} {m : R}

def gap (p q t : P R) (m c x : R) := m*p.val x - (q.val x+c*t.val x)
noncomputable def slope (p q t : P R) (m c x : R) :=
  m*(p.wr q).val x-c*(t.wr q).val x

theorem gapPoly : Expr (gap p q t m c) :=
  ((Expr.const _).mul p.poly).sub (q.poly.add ((Expr.const _).mul t.poly))

theorem slopePoly : Expr (slope p q t m c) :=
  ((Expr.const _).mul (p.wr q).poly).sub ((Expr.const _).mul (t.wr q).poly)

def Step (f g : R → R) :=
  Roll f g ∧ ((∃ x, 0 ≤ x ∧ f x ≠ 0) → (∃ x, 0 ≤ x ∧ f x = 0) →
      ∃ x, 0 ≤ x ∧ g x ≠ 0)

theorem step1 (hc : CompleteUnit R) (qp : ∀ x, 0≤x → 0<q.val x) :
    Step (gap p q t m c) (slope p q t m c) := by
  have h := ((Diff.const m).mul p.diff).sub (q.diff.add ((Diff.const c).mul t.diff))
  apply descend hc gapPoly slopePoly h q.poly q.der.poly q.diff (Expr.const 1) qp
    (fun _ _ => zero_lt_one)
  intro x; unfold slope gap P.wr Critical.W; dsimp; grind

theorem step2 (hc : CompleteUnit R) (qp : ∀ x, 0≤x → 0<q.val x)
    (ep : ∀ x, 0≤x → 0<(t.wr q).val x) (mp : 0<m) :
    Step (slope p q t m c) (p.triple q t).val := by
  have h := ((Diff.const m).mul (p.wrDiff q)).sub ((Diff.const c).mul (t.wrDiff q))
  obtain ⟨df,ed,dd⟩ := (t.wr q).poly.diff
  have e := funext (dd.unique (t.wrDiff q))
  subst df
  apply descend hc slopePoly (p.triple q t).poly h (t.wr q).poly ed dd
    ((Expr.const m).mul q.poly) ep (fun x l => mul_pos mp (qp _ l))
  intro x
  have := congrArg (m*·) (p.wrLink q t x)
  unfold slope Critical.W at *
  grind

structure Pair (p q t : P R) (m c a b : R) : Prop where
  mp : 0<m
  cp : 0<c
  lo : 0≤a
  lt : a<b
  left : gap p q t m c a=0
  right : gap p q t m c b=0
  below : ∀ x, 0≤x → gap p q t m c x ≤ 0

namespace Pair
variable (h : Pair p q t m c a b)
include h

theorem tangent (xp : 0<x) (z : gap p q t m c x=0) : slope p q t m c x=0 := by
  have d := ((Diff.const m).mul p.diff).sub (q.diff.add ((Diff.const c).mul t.diff))
  have k := peakZero d (Diff.const 1) (fun _ _ => zero_lt_one) xp
    ⟨1,zero_lt_one,by
      intro y l _ _
      change gap p q t m c y / 1 ≤ gap p q t m c x / 1
      have := h.below y l
      rw [z,Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.inv_one]; grind⟩
  have j := congrArg (·*q.der.val x) z
  unfold gap at j
  unfold slope P.wr Critical.W at *
  dsimp at *
  have := congrArg (·*q.val x) k
  grind

theorem middle (hc : CompleteUnit R) (qp : ∀ x, 0≤x → 0<q.val x) :
    ∃ x, a<x ∧ x<b ∧ slope p q t m c x=0 := by
  obtain ⟨x,l,u,z⟩ := (step1 hc qp).1.1 a b h.lo h.lt h.left h.right
  exact ⟨x,l,u,z.root⟩

theorem nonzero (hc : CompleteUnit R) (qp : ∀ x, 0≤x → 0<q.val x)
    (ep : ∀ x, 0≤x → 0<(t.wr q).val x)
    (neq : ∃ x, 0≤x ∧ gap p q t m c x ≠ 0) :
    ∃ x, 0≤x ∧ (p.triple q t).val x ≠ 0 := by
  obtain ⟨x,l,u,z⟩ := h.middle hc qp
  exact (step2 hc qp ep h.mp).2 ((step1 hc qp).2 neq ⟨a,h.lo,h.left⟩)
    ⟨x,le_trans h.lo (le_of_lt l),z⟩

theorem crossings (hc : CompleteUnit R) (qp : ∀ x, 0≤x → 0<q.val x)
    (ep : ∀ x, 0≤x → 0<(t.wr q).val x) :
    ∃ z, a<z ∧ z<b ∧ Mult (p.triple q t).val z 1 ∧
      (0<a → ∃ w, a<w ∧ w<z ∧ Mult (p.triple q t).val w 1) := by
  obtain ⟨x,l,u,z⟩ := h.middle hc qp
  have xp := lt_of_le_of_lt h.lo l
  have v := (step2 (p:=p) (c:=c) hc qp ep h.mp).1.1
  obtain ⟨r,p1,p2,d⟩ := v x b (le_of_lt xp) u z (h.tangent (lt_trans xp u) h.right)
  refine ⟨r,lt_trans l p1,p2,d,?_⟩
  intro ap
  obtain ⟨s,j,k,w⟩ := v a x h.lo l (h.tangent ap h.left) z
  exact ⟨s,j,lt_trans k p1,w⟩
end Pair
#print axioms Pair.crossings
end Switch
