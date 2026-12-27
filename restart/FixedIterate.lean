import FixedComplete
import FixedDivide
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
variable {xs : List R} {e t K L w : R}

noncomputable def error (xs : List R) (t : R) (p q : R → R) (x : R) :=
  E 1 p x + t*(p x*p x) - roots xs x*(1+x*q x)

structure Config (n : Nat) (K L e t : R) : Prop where
  epos : 0 < e
  Kdef : K = cost R (n+n) n
  start : L*((n:R)+1)*(3:R)^n*3^n ≤ e
  step : 2*(L*((n:R)+1)*(2*(3^n+2*K*e)+K*e)*K) ≤ 1
  small : 4*(((n+n:R)+1)*K*e) ≤ 1
  lo : -L ≤ t
  hi : t ≤ L

structure Stage (xs : List R) (K e t : R) (i : Nat) where
  p : R → R
  q : R → R
  pbound : Bound xs.length ((3:R)^xs.length+2*K*e-2*K*halves e i) p
  qbound : Bound (xs.length+xs.length) (2*K*e-2*K*halves e i) q
  err : Bound (xs.length+xs.length) (halves e i) (error xs t p q)

namespace Config
variable (h : Config xs.length K L e t)
include h

theorem kp : 0 < K := by rw [h.Kdef]; exact costPos _ _

theorem first (u : Nodes xs) : ∃ _s : Stage xs K e t 0, True := by
  obtain ⟨p,hp,j⟩ := solveE (rootBound u) (a:=1) (le_refl _)
  have eq : error xs t p (fun _ => 0) = fun x => t*(p x*p x) := by
    funext x; unfold error; rw [j]; grind
  have b := Universal.times (bmul hp hp) h.lo h.hi
  have c := h.start
  have z : halves e 0=e := by unfold halves; grind
  exact ⟨⟨p,fun _ => 0,mono hp (by rw [z]; grind),zeroB _ (by rw [z]; grind),
    by rw [eq]; exact mono b (by rw [z]; grind)⟩,trivial⟩

theorem next (u : Nodes xs) (s : Stage xs K e t n) :
    ∃ r : Stage xs K e t (n+1),
      Bound xs.length (K*halves e n) (fun x => r.p x-s.p x) ∧
      Bound (xs.length+xs.length) (K*halves e n) (fun x => r.q x-s.q x) := by
  obtain ⟨v,q,hv,hq,eq⟩ := division s.err u
  rw [←h.Kdef] at hv hq
  obtain ⟨p,hp,j⟩ := solveE (negB hv) (a:=1) (le_refl _)
  have id : error xs t (fun x => s.p x+p x) (fun x => s.q x+q x) =
      fun x => t*((s.p x+s.p x+p x)*p x) := by
    funext x
    have d := eq x
    unfold error at *
    rw [addE (asExpr s.pbound) (asExpr hp),j]
    grind
  have b := halvesOk h.epos
  have half := congrArg (K * ·) (b.half n)
  have nz := mul_pos h.kp (b.pos n)
  have le := mul_le_mul_of_nonneg_left (b.le n) (le_of_lt h.kp)
  have z : halves e 0 = e := by unfold halves; grind
  have v1 := mono (plus (plus s.pbound s.pbound) hp)
    (show _ ≤ 2*((3:R)^xs.length+2*K*e)+K*e by rw [z] at le; grind)
  have w := Universal.times (bmul v1 hp) h.lo h.hi
  have j1 := mul_le_mul_of_nonneg_right h.step (le_of_lt (b.pos n))
  have j2 := b.half n
  refine ⟨⟨_,_,mono (plus s.pbound hp) (by grind),mono (plus s.qbound hq) (by grind),
    by rw [id]; exact mono w (by grind)⟩,?_,?_⟩
  · change Bound _ _ (fun x => s.p x+p x-s.p x)
    rw [show (fun x => s.p x+p x-s.p x)=p by funext; grind]
    exact hp
  · change Bound _ _ (fun x => s.q x+q x-s.q x)
    rw [show (fun x => s.q x+q x-s.q x)=q by funext; grind]
    exact hq

end Config
end Fixed
