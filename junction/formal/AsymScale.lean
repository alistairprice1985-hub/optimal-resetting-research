import AsymWitness
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
/-- Dimensional variables scaled to remove all singularities at x=a=0. -/
structure Scaled (R : Type) where
  x : R
  T : R
  Y : R
  m : R
  p : R
  d : R
  n : R

namespace Scaled
variable (s : Scaled R)
def A := s.x*(1/24)+s.m*(1/6)
def B := s.x*(1/720)+s.m*(1/120+s.m*4*s.p)
def Q (w : Point R) := s.x*w.J+w.b*s.m+s.x*(s.A/(w.c*s.n))
def V := s.x*(s.d*s.T+1)^2+(s.d*(s.Y+s.T*s.x)+s.x)^2/s.n
def first (w : Point R) := w.b*s.m*w.A - s.x*(s.n*s.T+s.x/s.n)*s.p
def last (w : Point R) := s.d*s.d*s.Y/s.n-s.Q w
def bend (w : Point R) := w.c*s.n*(w.b*s.m*s.p)-
    (s.x*s.B+s.Q w*s.A+w.c*s.n*(s.x*w.D+w.b*s.m*w.A+s.V))
structure Good (w : Point R) (s : Scaled R) : Prop where
  sp : w.A < s.p
  ps : s.p < 1/6
  fits : s.Y+s.T*s.x < 1
  first : 0 < s.first w
  last : 0 < s.last w
  bend : 0 < s.bend w
end Scaled

variable {x a b k t F G : R}
def scaled (z : Params R) (T : R) : Scaled R :=
  ⟨z.a,T,z.Y,z.a*z.m,z.p,z.a*z.d,z.a*z.n⟩

theorem cancel (a : R) (h : 0 < b) : b*(a/b) = a := by
  have u := Field.mul_inv_cancel (a:=b) (by grind)
  rw [Field.div_eq_mul_inv]
  rw [show b*(a*b⁻¹)=a*(b*b⁻¹) by grind,u,Semiring.mul_one]

theorem common (h : 0 < x) (u : 0 < b) (a : R) :
    x*a/(x*b) = a/b := by
  have t := mul_pos h u
  have k := cancel a u
  apply le_antisymm
  · apply (mul_le_mul_iff_of_pos_left t).mp
    rw [cancel _ t,Semiring.mul_assoc,k]; exact le_refl _
  apply (mul_le_mul_iff_of_pos_left t).mp
  rw [cancel _ t,Semiring.mul_assoc,k]; exact le_refl _

theorem scaledQ (w : Point R) (h : 0 < z.a) (u : 0 < z.n) :
    (scaled z t).Q w = z.a*uq w z := by
  have e := common h (mul_pos w.hc u) (ua z)
  have i : (scaled z t).A=z.a*ua z := by unfold Scaled.A scaled ua; dsimp; grind
  unfold Scaled.Q uq
  rw [i]
  simp only [scaled]
  rw [show w.c*(z.a*z.n) = z.a*(w.c*z.n) by grind,e]
  grind

theorem squareQuot (h : 0 < x) (u : 0 < b) (a : R) :
    (x*a)^2/(x*b)=x*(a^2/b) := by
  rw [show (x*a)^2=x*(x*a^2) by grind,common h u,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  grind

theorem scaledV (h : 0 < z.a) (u : 0 < z.n) (i : z.t=t*z.a) :
    (scaled z t).V = z.a*uv z := by
  simp only [Scaled.V,scaled,uv,i]
  rw [show z.a*z.d*(z.Y+t*z.a)+z.a=z.a*(z.d*(z.Y+t*z.a)+1) by grind,squareQuot h u]
  grind

theorem unscale (w : Point R) (h : 0 < z.a) (u : 0 < z.n) (i : z.t=t*z.a)
    (l : z.L=4*z.a) (q : (scaled z t).Good w) :
    (z.n*z.t+1/z.n)*z.p < w.b*z.m*w.A ∧ uq w z < z.d*z.d*z.Y/z.n ∧
    ub z + uq w z * ua z + w.c*z.n*(w.D+w.b*z.m*w.A+uv z) < w.c*z.n*(w.b*z.m*z.p) := by
  have a := q.first
  have b := q.last
  have c := q.bend
  unfold Scaled.first at a
  unfold Scaled.last at b
  unfold Scaled.bend at c
  rw [scaledQ w h u] at b c
  rw [scaledV h u i] at c
  have e := common h u 1
  rw [Semiring.mul_one] at e
  have v := common h u (z.a*(z.d*z.d*z.Y))
  rw [Field.div_eq_mul_inv (a:=z.a*(z.d*z.d*z.Y)) (b:=z.n)] at v
  simp only [scaled,e] at a b
  rw [show z.a*z.d*(z.a*z.d)*z.Y = z.a*(z.a*(z.d*z.d*z.Y)) by grind,v] at b
  refine ⟨?_,?_,?_⟩
  · rw [i]; apply (mul_lt_mul_iff_of_pos_left h).mp; grind
  · rw [Field.div_eq_mul_inv]; apply (mul_lt_mul_iff_of_pos_left h).mp; grind
  have e1 : (scaled z t).A=z.a*ua z := by simp only [Scaled.A,scaled,ua]; grind
  have e2 : (scaled z t).B=z.a*ub z := by simp only [Scaled.B,scaled,ub,l]; grind
  rw [e1,e2] at c
  simp only [scaled] at c
  apply (mul_lt_mul_iff_of_pos_left (mul_pos h h)).mp; grind
#print axioms unscale
end Asym
