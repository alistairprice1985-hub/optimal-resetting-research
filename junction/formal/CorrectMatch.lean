import CorrectProfile
import CorrectSwitch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Coexist
abbrev Windows (R : Type) := Nat → R → R → R
variable {F G : Windows R} {p q : R → R} {y a b u v : R}

/-- Uniform convergence on a rate window, parameterized by the unit interval.
Only convergence at a single end of the parameter interval is required. -/
structure Fits (F : Windows R) (y : R) (p : R → R) (x : R) where
  coord : R → R
  covers : ∃ r, Inside 1 r ∧ coord r=x
  conv : ∀ d, 0 < d → Late (fun i => ∀ r, Inside 1 r →
    DiskProof.Close (p (coord r)) d (F i y r))

theorem wins (f : Fits F y p u) (g : Fits G y q v)
    (ap : 0 < a) (bp : 0 < b) {s t : R}
    (h : a*p u+s=0) (k : ∀ x, 0 ≤ b*q x+t) (gap : a*t<b*s) :
    Late (fun i => Wins (F i) (G i) y) := by
  obtain ⟨x,j,e⟩ := f.covers
  have ab := mul_pos ap bp
  let d := (4*(a*b))⁻¹*(b*s-a*t)
  have z : 0<4*(a*b) := by grind
  have dp : 0<d := mul_pos (inv_pos_iff.mpr z) (by grind)
  have de : 4*(a*b)*d=b*s-a*t := by
    unfold d; rw [←Semiring.mul_assoc, Field.mul_inv_cancel (by grind)]; grind
  apply ((f.conv d dp).and (g.conv d dp)).imp
  intro i ij
  refine ⟨x,j,fun r ir => ?_⟩
  have m := (ij.1 x j).2
  rw [e] at m
  have n := (ij.2 r ir).1
  have := mul_nonneg (le_of_lt ap) (k (g.coord r))
  have l := mul_lt_mul_of_pos_left m ab
  have o := mul_lt_mul_of_pos_left n ab
  apply (mul_lt_mul_iff_of_pos_left ab).mp
  have h2 : b*(a*p u+s)=0 := by rw [h, Semiring.mul_zero]
  have h3 := mul_pos ab dp
  grind

structure Regular (F : Windows R) : Prop where
  cont : ∀ i, Coexist.Cont 1 (F i)
  diff : ∀ i y, Inside 1 y → ∃ q, Short.D (F i y) q

theorem tieLate (hc : CompleteUnit R) (f : Regular F) (g : Regular G)
    (l : Late (fun i => Wins (F i) (G i) 0)) (r : Late (fun i => Wins (G i) (F i) 1)) :
    Late (fun i => Tie (F i) (G i)) :=
  (l.and r).imp (fun i h => switch hc (f.cont i) (g.cont i) (f.diff i) (g.diff i) h.1 h.2)

variable {H D B g : R}
structure Two (F G : Windows R) (y H D B g v : R) where
  x : R
  z : R
  lowMin : 2*v*B*x=1
  highMin : 2*g*z=H-D*v
  left : Fits F y (low B v) x
  right : Fits G y (fun t => -peak H D g t v) z

theorem compete (vp : 0 < v) (bp : 0 < B) (gp : 0 < g) (w : Two F G y H D B g v) :
    (score H D B 4 v < 4*g → Late (fun i => Wins (F i) (G i) y)) ∧
    (4*g < score H D B 4 v → Late (fun i => Wins (G i) (F i) y)) := by
  have a : 0 < 4*v^2*B := by have := mul_pos (mul_pos vp vp) bp;grind
  have b : 0 < 4*g := by grind
  have j := lowId vp w.x B
  rw [w.lowMin] at j
  have l := highId H D g v w.z
  rw [w.highMin] at l
  constructor
  · intro h
    exact wins w.left w.right a b (s:=1) (t:=(H-D*v)^2) (by grind)
      (fun x => by rw [highId];exact sq_nonneg) (by unfold score at h;grind)
  intro h
  exact wins w.right w.left b a (s:=(H-D*v)^2) (t:=1) (by grind)
    (fun x => by rw [lowId vp];exact sq_nonneg) (by unfold score at h;grind)

#print axioms compete
#print axioms tieLate
end Correct
