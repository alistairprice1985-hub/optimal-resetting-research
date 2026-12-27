import DelayExtrema
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}

/-- Polynomial with a canonical differentiation operation for iterating rows. -/
structure P (R : Type) [Field R] where
  val : R → R
  poly : Expr val

namespace P
noncomputable def der (p : P R) : P R :=
  ⟨Classical.choose p.poly.diff,(Classical.choose_spec p.poly.diff).1⟩

theorem diff (p : P R) : Diff p.val p.der.val :=
  (Classical.choose_spec p.poly.diff).2

noncomputable def wr (p q : P R) : P R :=
  ⟨W p.val p.der.val q.val q.der.val,
    (p.der.poly.mul q.poly).sub (p.poly.mul q.der.poly)⟩

theorem wrDiff (p q : P R) :
    Diff (p.wr q).val (fun x => p.der.der.val x*q.val x-p.val x*q.der.der.val x) := by
  apply ((p.der.diff.mul q.diff).sub (p.diff.mul q.der.diff)).eq
  intro x; grind

theorem link (p q : P R) (x : R) :
    W (p.wr q).val (fun x => p.der.der.val x*q.val x-p.val x*q.der.der.val x)
      q.der.val q.der.der.val x = q.val x*(p.der.wr q.der).val x := by
  unfold wr Critical.W; dsimp; grind

noncomputable def triple (p q t : P R) : P R :=
  ⟨fun x => (q.val x*(t.der.val x*p.der.der.val x-p.der.val x*t.der.der.val x) -
     t.val x*(q.der.val x*p.der.der.val x-p.der.val x*q.der.der.val x))+
     p.val x*(q.der.val x*t.der.der.val x-t.der.val x*q.der.der.val x),
    ((q.poly.mul ((t.der.poly.mul p.der.der.poly).sub (p.der.poly.mul t.der.der.poly))).sub
      (t.poly.mul ((q.der.poly.mul p.der.der.poly).sub (p.der.poly.mul q.der.der.poly)))).add
      (p.poly.mul ((q.der.poly.mul t.der.der.poly).sub (t.der.poly.mul q.der.der.poly)))⟩

noncomputable def diff3 (p q t : P R) := fun x =>
  (q.val x*(t.der.val x*p.der.der.der.val x-p.der.val x*t.der.der.der.val x) -
   t.val x*(q.der.val x*p.der.der.der.val x-p.der.val x*q.der.der.der.val x))+
   p.val x*(q.der.val x*t.der.der.der.val x-t.der.val x*q.der.der.der.val x)

theorem tripleDiff (p q t : P R) : Diff (p.triple q t).val (diff3 p q t) := by
  apply (((q.diff.mul ((t.der.diff.mul p.der.der.diff).sub (p.der.diff.mul t.der.der.diff))).sub
    (t.diff.mul ((q.der.diff.mul p.der.der.diff).sub (p.der.diff.mul q.der.der.diff)))).add
    (p.diff.mul ((q.der.diff.mul t.der.der.diff).sub (t.der.diff.mul q.der.der.diff)))).eq
  intro x; unfold diff3; grind

theorem tripleLink (p q t : P R) (x : R) :
    (t.wr q).val x*(p.der.triple q.der t.der).val x =
    W (p.triple q t).val (diff3 p q t)
      (t.der.wr q.der).val
      (fun x => t.der.der.der.val x*q.der.val x-t.der.val x*q.der.der.der.val x) x := by
  unfold wr Critical.W triple diff3; dsimp; grind

theorem wrLink (p q t : P R) (x : R) :
    q.val x*(p.triple q t).val x =
    W (p.wr q).val (fun x => p.der.der.val x*q.val x-p.val x*q.der.der.val x)
      (t.wr q).val (fun x => t.der.der.val x*q.val x-t.val x*q.der.der.val x) x := by
  unfold wr Critical.W triple; dsimp; grind

end P

/-- Holtz input after dropping the zero constant term, in raw derivative form.
For t=xq the n conditions say that the adjacent Taylor minors are positive. -/
def Newton : Nat → P R → P R → Prop
| 0, _, _ => True
| n+1, q, t => 0 < (t.wr q).val 0 ∧ Newton n q.der t.der

#print axioms P.tripleLink
#print axioms P.wrLink
end Switch
