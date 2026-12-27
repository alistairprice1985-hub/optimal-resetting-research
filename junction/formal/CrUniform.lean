import CrSpatial
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}
variable {T : Type} {l : Law T R (fun _ => True)}

/-- Elementary unit-uniform integration inputs. -/
structure Uniform (l : Law T R (fun _ => True)) where
  U : T → R
  in01 : ∀ t, Inside 1 (U t)
  reg : l.ok U
  mean : l.I U = 1/2
  second : l.I (fun t => U t*U t) = 1/3
  min_reg : ∀ t, l.ok (fun u => low (U t) (U u))
  min_int : ∀ t, l.I (fun u => low (U t) (U u)) = U t-(1/2)*(U t*U t)

namespace Uniform
variable (u : Uniform l)

noncomputable def b (t : T) := l.I (fun s => low (u.U t) (u.U s))

theorem b_ok : l.ok u.b := by
  have e : u.b = fun t => u.U t+(-(1/2))*(u.U t*u.U t) := by
    funext t; rw [b,u.min_int]; grind
  rw [e]
  exact l.add _ _ u.reg (l.mul _ _ (l.constant _) (l.mul _ _ u.reg u.reg))

theorem b_integral : l.I u.b = 1/3 := by
  have e : u.b = fun t => 0 + 1*u.U t+(-(1/2))*(u.U t*u.U t) := by
    funext t; rw [b,u.min_int]; grind
  rw [e,l.quadratic u.reg,u.mean,u.second]
  have e2 : (2:R)*(1/2) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have e3 : (3:R)*(1/3) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have := congrArg (· * ((1:R)/3)) e2
  grind

theorem low_affine (c a x y : R) (h : 0 < a) :
    low (c+a*x) (c+a*y) = c+a*(low x y) := by
  unfold low; split <;> split
  · rfl
  · have : x ≤ y := (mul_le_mul_iff_of_pos_left h).mp (by grind)
    grind
  · have := mul_le_mul_of_nonneg_left (show x ≤ y by assumption) (le_of_lt h)
    grind
  · rfl

theorem within (c a : R) (h : 0 < a) (t : T) :
    l.I (fun s => low (c+a*u.U t) (c+a*u.U s)) = c+a*u.b t := by
  simp only [low_affine c a _ _ h]
  have k := u.min_reg t
  rw [l.sum _ _ (l.constant _) (l.mul _ _ (l.constant a) k),l.value,l.factor _ _ k]
  rfl

theorem withinZero (a : R) (h : 0 < a) (t : T) :
    l.I (fun s => low (a*u.U t) (a*u.U s)) = a*u.b t := by
  simpa only [show ∀ x : R, 0 + x = x by intro x; grind] using u.within 0 a h t

theorem edge (a k : R) (h : 0 < a) (p : 0 < k) (t s : T) :
    a*u.U t ≤ a+k*u.U s := by
  have := mul_nonneg (le_of_lt p) (u.in01 s).1
  have := mul_le_mul_of_nonneg_left (u.in01 t).2 (le_of_lt h)
  grind

theorem before (a k : R) (h : 0 < a) (p : 0 < k) (t : T) :
    l.I (fun s => low (a*u.U t) (a+k*u.U s)) = a*u.U t := by
  have e : (fun s => low (a*u.U t) (a+k*u.U s)) = fun _ => a*u.U t := by
    funext s; unfold low; split
    · rfl
    · have := u.edge a k h p t s; grind
  rw [e,l.value]

theorem after (a k : R) (h : 0 < a) (p : 0 < k) (t : T) :
    l.I (fun s => low (a+k*u.U t) (a*u.U s)) = a*(1/2) := by
  have e : (fun s => low (a+k*u.U t) (a*u.U s)) = fun s => a*u.U s := by
    funext s; unfold low; split
    · have := u.edge a k h p s t; grind
    · rfl
  rw [e,l.factor _ _ u.reg,u.mean]
end Uniform
end Cr
