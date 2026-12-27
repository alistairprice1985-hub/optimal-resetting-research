import CrShort
import CrPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}
variable {T U V : Type} {z : Params R}
variable {s : StringData R (Bool × T) E z.Y z.m} {l : StringData R (Bool × U) V z.Y z.n}

noncomputable def build (c : Cert z) (a : Short (z:=z) s) (b : Long (z:=z) l)
    (u : Path R z.Y) : Model z where
  P := u.P
  S := u.S
  W := u.W
  U := s.arc.series
  V := l.arc.series
  pg := u.pg
  sg := u.sg
  wg := u.pg.add u.pg
  ug := s.arc.good
  vg := l.arc.good
  h := s.higher 0
  q := l.moment
  v := l.higher
  short := a.data c
  long := fun _ i => b.data i
  path := fun y _ _ j => u.path y j
  su := fun _ i _ j => by
    have g := s.spectral i j
    rw [a.first c i] at g
    exact g
  sv := fun _ i _ j => l.spectral i j
  p0 := fun _ _ => by simp only [Path.P]; grind
  s0 := fun _ _ => by simp only [Path.S]; grind
  w0 := fun y _ => u.w0 y
  u0 := fun y i => by
    have g := s.coeff i
    rw [a.first c i,a.unchanged y] at g
    exact g
  v0 := fun _ i => l.coeff i

def objective (s : StringData R (Bool × T) E z.Y z.m)
    (l : StringData R (Bool × U) V z.Y z.n) (u : Path R z.Y) (y r : R) :=
  mean (u.P.atR y r) (u.S.atR y r) (u.W.atR y r)
    (z.m*s.law.I (s.val (s.f y r))) (z.n*l.law.I (l.val (l.f y r))) r

theorem replace {M N : R → R → R} (h : Coexistence Y M)
    (e : ∀ y, Inside Y y → ∀ r, 0 ≤ r → M y r = N y r) :
    Coexistence Y N := by
  obtain ⟨y,p,q,⟨d,dp,h⟩,small,t,tp,eq⟩ := h
  have w := e y ⟨le_of_lt p,le_of_lt q⟩
  have z := w 0 (le_refl _)
  refine ⟨y,p,q,⟨d,dp,?_⟩,?_,t,tp,?_⟩
  · intro ε ep
    obtain ⟨k,kp,v⟩ := h ε ep
    refine ⟨k,kp,?_⟩
    intro r rp rk
    rw [←w r (le_of_lt rp),←z]
    exact v r rp rk
  · intro r rp
    rw [←z,←w r rp]
    exact small r rp
  · rw [←w t (le_of_lt tp),←z]
    exact eq

theorem transfer (hc : CompleteUnit R) (c : Cert z) (a : Short (z:=z) s) (b : Long (z:=z) l)
    (u : Path R z.Y) : Coexistence z.Y (objective (z:=z) s l u) := by
  apply replace (coexist hc c (build c a b u))
  intro y i r j
  rw [Model.equation,objective,←s.value i j,←l.value i j]
  rfl

theorem threshold (hc : CompleteUnit R) :
    let z := Sample.data R
    (2:R)/9 < z.K*z.L^2 ∧ z.K*z.L^2 < (2:R)/9 + 1/1000000000000 ∧
      ∀ {s : StringData R (Bool × T) E z.Y z.m} {l : StringData R (Bool × U) V z.Y z.n},
      Short (z:=z) s → Long (z:=z) l → ∀ u : Path R z.Y, Coexistence z.Y (objective (z:=z) s l u) := by
  obtain ⟨c,p,q,_⟩ := threshold_witness hc
  exact ⟨p,q,fun a b u => transfer hc c a b u⟩

#print axioms transfer
#print axioms threshold
end Cr
