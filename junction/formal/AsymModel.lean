import AsymCoexist
import AsymHead
import AsymRoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Cr
variable {E : Type} {Y r m p h u : R}
variable {T U V : Type} 
variable {s : StringData R (Bool × T) E z.Y z.m} {l : StringData R (Bool × U) V z.Y z.n}

noncomputable def build (c : Witness w H z) (a : Short (z:=z) s) (b : Long (z:=z) l)
    (u : Road w z.Y) : Model w z where
  P := u.base.P
  S := u.base.S
  T := u.T
  W := u.W
  U := s.arc.series
  V := l.arc.series
  pg := u.base.pg
  sg := u.base.sg
  tg := u.tg
  wg := u.wg
  ug := s.arc.good
  vg := l.arc.good
  h := s.higher 0
  q := l.moment
  v := l.higher
  short := Head.data a c
  long := fun _ i => b.data i
  path := fun y _ _ j => ⟨(u.base.path y j).1,(u.base.path y j).2.1,u.tl y _ j,u.wl y _ j⟩
  su := fun _ i _ j => by
    have g := s.spectral i j
    rw [Head.first a c i] at g
    exact g
  sv := fun _ i _ j => l.spectral i j
  p0 := fun _ _ => by simp only [Path.P]; grind
  s0 := fun _ _ => by simp only [Path.S]; grind
  t0 := fun y _ => u.t0 y
  w0 := fun y _ => u.w0 y
  u0 := fun y i => by
    have g := s.coeff i
    rw [Head.first a c i,a.unchanged y] at g
    exact g
  v0 := fun _ i => l.coeff i

def objective (s : StringData R (Bool × T) E z.Y z.m)
    (l : StringData R (Bool × U) V z.Y z.n) (u : Road w z.Y) (y r : R) :=
  mean (u.base.P.atR y r) (u.base.S.atR y r) (u.T.atR y r) (u.W.atR y r)
    (z.m*s.law.I (s.val (s.f y r))) (z.n*l.law.I (l.val (l.f y r))) r

theorem transfer (hc : CompleteUnit R) (c : Witness w H z) (a : Short (z:=z) s) (b : Long (z:=z) l)
    (u : Road w z.Y) : Coexistence z.Y (objective (z:=z) s l u) := by
  apply replace (coexist hc c (build c a b u))
  intro y i r j
  rw [Model.equation,objective,←s.value i j,←l.value i j]
  rfl

#print axioms transfer
end Asym
