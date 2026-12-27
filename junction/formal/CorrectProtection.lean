import CorrectPositive
import CorrectThin
import CorrectFinite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
open Short.Vol Gate
namespace Race
variable (j : Race u) (w : ∀ i, Stripe (u i)) {V F J : R}
variable {L δ : R} {N C0 : Nat → R}
structure Thin {u : Nat → Tip R} (j : Race u) (w : ∀ i, Stripe (u i))
    (V L : R) (N : Nat → R) : Prop where
  length : ∀ i, (w i).L=L
  speed : ∀ i, (w i).v=V
  height : ∀ i, j.cost w i 0= -N i
variable (t : Thin j w V L N)
include t
theorem calibration (i : Nat) (e : Raw.coeff j.b j.c j.k (u i).m=(u i).e^4*C0 i) :
    1-(u i).e^2*N i=(w i).v*(u i).e*((u i).e^4*C0 i)*(w i).n.model.mass := by
  have h := (w i).initial j.f.part
  rw [e] at h
  have y := t.height i
  unfold cost at y
  rw [y] at h;grind

theorem inverseWidth (nl : Lim N J) : Lim (fun i => (w i).d) j.B := by
  obtain ⟨C,l,e⟩ := j.s.scaledLoad j.b j.c j.k
  have y := j.s.el
  have z := ((Lim.const 1).sub (y.sq.mul nl)).sub
    ((((Lim.const V).mul (y.pow 5)).mul l).mul (Lim.const L))
  apply z.ratio (l.mul ((Lim.const 1).sub (y.pow 8))) (by grind) _ (by unfold B;grind)
  apply Late.all
  intro i
  obtain ⟨m,_⟩ := Cell.longForm (w i).n (le_of_lt (mul_pos (w i).vp (u i).ep))
    (le_of_lt (w i).tp) (w i).fits
  have h := Finite.scaleDepth (w i).dy (u i).ke m (j.calibration w t (C0:=C) i (e i))
  rw [t.speed i,t.length i] at h
  exact h

theorem protectedWindow (nl : Lim N J) (p : 1<3*(J-(j.H+1)*δ)*V^2*j.B) :
    Late (fun i => ∀ x : R, 0<x → x≤(u i).e*δ → ¬Winner (j.cost w i) x) := by
  obtain ⟨C,l,e⟩ := j.s.scaledLoad j.b j.c j.k
  have d := j.inverseWidth w t nl
  have r := j.s.el.sq
  have u1 := ((Lim.const 3).mul (nl.sub (Lim.const ((j.H+1)*δ)))).mul (Lim.const (V^2))
  have u2 := (Lim.const 1).sub (r.mul nl)
  have u3 := (((((Lim.const 10).mul r).mul l).mul (Lim.const (L^2))).mul (Lim.const (V^2))).mul d
  have z := ((u1.mul d).sub (u2.add u3)).low (y:=0) (by change 0<_;grind)
  obtain ⟨_,_,a⟩ := j.s.establishBounds j.f j.hp
  apply ((z.and a).and j.contrast).imp
  rintro i ⟨⟨safe,sl,h,_⟩,kp⟩ x xp xd bad
  have m := Cell.longBound (w i).n (le_of_lt (mul_pos (w i).vp (u i).ep)) (le_of_lt (w i).tp)
    (w i).fits (le_of_lt kp)
  have bp : 0<C i := by
    have g : 0<Raw.coeff j.b j.c j.k (u i).m :=
      mul_pos (Raw.loadPos j.f.part (u i).m) j.f.part.kp
    have q := mul_pos (u i).ep (u i).ep
    apply (mul_lt_mul_iff_of_pos_left (show 0<(u i).e^4 by have := mul_pos q q;grind)).mp
    rw [←e i];grind
  have f := Finite.small (w i).vp (u i).ep (w i).dp bp (w i).dy
    (j.calibration w t (C0:=C) i (e i)) m (h:=(j.H+1)*δ)
    (by rw [t.speed i,t.length i];grind)
  rw [←e i] at f
  have g := Finite.convert j.f.part.bp j.f.part.cp (mp (u i).m) f
  have y := Raw.endpointWindow j.f.part (u i).m (w i).n xp
    (mul_nonneg (le_of_lt (u i).ep) (show 0≤j.H+1 by have := j.hp;grind)) h sl xd (by
      rw [show (u i).e*(j.H+1)*((u i).e*δ)=(u i).e^2*((j.H+1)*δ) by grind];exact g)
  exact (not_le_of_gt y) ((((w i).winner j.f.part).mp bad).2 _ (le_refl _))
#print axioms protectedWindow
end Race
end Tip
end Correct
