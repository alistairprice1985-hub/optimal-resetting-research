import DiskFull
import HighH
import HighHalf
import HighInput
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

/-- Cartesian coordinates. All squares used in disk certificates
    are ordinary scalar squares in the ordered ground field. -/
structure C (R : Type) where
  re : R
  im : R

def real (a : R) : C R := ⟨a,0⟩
instance : Add (C R) := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Sub (C R) := ⟨fun a b => ⟨a.re-b.re,a.im-b.im⟩⟩
instance : Mul (C R) := ⟨fun a b => ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩

def val (U V : Plane R) (x y : R) : C R := ⟨U x y,V x y⟩
def sqn (w : C R) := w.re^2+w.im^2

class Euclidean (R : Type) [Field R] [LE R] where
  mag : C R → R
  nn : ∀ z, 0 ≤ mag z
  sq : ∀ z, (mag z)^2 = z.re^2+z.im^2
export Euclidean (mag)

theorem metric (hc : CompleteUnit R) : Nonempty (Euclidean R) := by
  have e : ∀ z : C R, ∃ m, 0 ≤ m ∧ m^2 = z.re^2+z.im^2 := by
    intro z
    by_cases p : 0 < z.re^2+z.im^2
    · obtain ⟨u,q,g⟩ := positiveRoot hc p
      exact ⟨u,by grind,g⟩
    have := sq_nonneg (a:=z.re)
    have := sq_nonneg (a:=z.im)
    exact ⟨0,by grind,by grind⟩
  exact ⟨⟨fun z => Classical.choose (e z),fun z => (Classical.choose_spec (e z)).1,
    fun z => (Classical.choose_spec (e z)).2⟩⟩

theorem sq_le (p : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_cases q : b < a
  · have := mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
    grind
  grind

theorem sq_eq (p : 0 ≤ a) (q : 0 ≤ b) (e : a^2=b^2) : a=b := by
  have := sq_le q (show a^2 ≤ b^2 by grind)
  have := sq_le p (show b^2 ≤ a^2 by grind)
  grind

variable [Euclidean R]
variable {u v' : C R}

theorem magNN (u : C R) : 0 ≤ mag u := Euclidean.nn _
theorem magSq (u : C R) : (mag u)^2 = u.re^2+u.im^2 := Euclidean.sq _

theorem magVal (U V : Plane R) (x y : R) :
    (mag (val U V x y))^2 = norm U V x y := magSq _

theorem magReal (h : 0 ≤ a) : mag (real a) = a := by
  apply sq_eq (magNN _) h
  rw [magSq]; unfold real; dsimp only; grind

theorem magMul (u v : C R) : mag (u*v) = mag u*mag v := by
  apply sq_eq (magNN _) (mul_nonneg (magNN _) (magNN _))
  rw [magSq,Moments.pow_mul_base,magSq,magSq]
  change (u.re*v.re-u.im*v.im)^2+(u.re*v.im+u.im*v.re)^2 = _
  grind

theorem magAdd (u v : C R) : mag (u+v) ≤ mag u+mag v := by
  have h := magNN u
  have t := magNN v
  have p : u.re*v.re+u.im*v.im ≤ mag u*mag v := by
    apply sq_le (mul_nonneg h t)
    rw [Moments.pow_mul_base,magSq,magSq]
    have := sq_nonneg (a:=u.re*v.im-u.im*v.re)
    grind
  apply sq_le (by grind)
  rw [magSq]
  change (u.re+v.re)^2+(u.im+v.im)^2 ≤ _
  have := magSq u
  have := magSq v
  grind

theorem magSub (u v : C R) : mag (u-v) ≤ mag u+mag v := by
  let w : C R := ⟨-v.re,-v.im⟩
  have e : mag w = mag v := by
    apply sq_eq (magNN _) (magNN _)
    rw [magSq,magSq]; unfold w; dsimp only; grind
  have r : u-v=u+w := by
    change C.mk (u.re-v.re) (u.im-v.im) = C.mk (u.re + -v.re) (u.im + -v.im)
    congr 1 <;> grind
  rw [r,←e]; exact magAdd _ _

theorem magShift (p : 0 ≤ a) (u : C R) :
    a-mag u ≤ mag (real a+u) ∧ mag (real a+u) ≤ a+mag u := by
  have e : real a+u-u = real a := by
    change C.mk (a+u.re-u.re) ((0:R)+u.im-u.im) = C.mk a 0
    congr 1 <;> grind
  have h := magSub (real a+u) u
  rw [e,magReal p] at h
  have j := magAdd (real a) u
  rw [magReal p] at j
  grind

#print axioms magShift

end Bridge
