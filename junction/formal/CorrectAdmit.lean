import CorrectEnergy
import CorrectLens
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
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R}
namespace Run
variable (j : Run u (A 1) H X Q) (f : Lens b c P S Y U W A k)
include j
theorem pick {σ : Nat → Nat} (h : Cofinal σ) : Run (fun i => u (σ i)) (A 1) H X Q :=
  ⟨j.el.pick h,j.xp,j.a0,fun i => j.size _,j.eq⟩
theorem moment : Lim (fun i => Raw.moment (u i).m) (A 1) := by
  have z := (j.el.mul j.converges.2.2.1).add (Lim.const (A 1))
  exact z.congr (fun i => by rw [(u i).identity (A 1)];grind) (by grind)

include f
theorem establishBounds (hp : 0<H) :
    ∃ d : R, 0<d ∧ Late (fun i =>
      Raw.moment (u i).m*(S 0).v≤(S 0).d ∧
      Raw.moment (u i).m-A 1≤(u i).e*(H+1) ∧
      (u i).e≤1 ∧ ∀ r : R, 0≤r → r≤384 → d*(1+Raw.moment (u i).m*r)≤A 2) := by
  have l := f.part
  have i : A 1*(S 0).v<(S 0).d := by
    have := f.slope
    have := mul_pos (mul_pos l.bp l.bp) l.cp
    grind
  have q := l.power.nn 1
  have a : 0<1+A 1*384 := by grind
  have o : 0<A 2 := by have := f.wm;grind
  obtain ⟨d,r⟩ := divide (show 0<2*(1+A 1*384) by grind) (A 2)
  have dp : 0<d := (mul_lt_mul_iff_of_pos_left (show 0<2*(1+A 1*384) by grind)).mp (by grind)
  have h := (j.moment.mul (Lim.const (S 0).v)).up i
  have y := j.converges.2.2.1.up (show H<H+1 by grind)
  have t := ((Lim.const d).mul ((Lim.const 1).add (j.moment.mul (Lim.const 384)))).up
    (show d*(1+A 1*384)<A 2 by grind)
  refine ⟨d,dp,?_⟩
  apply ((h.and y).and ((j.el.up zero_lt_one).and t)).imp
  rintro n ⟨⟨m,p⟩,e,b⟩
  refine ⟨le_of_lt m,?_,le_of_lt e,?_⟩
  · rw [←(u n).identity (A 1)]
    exact mul_le_mul_of_nonneg_left (le_of_lt p) (le_of_lt (u n).ep)
  intro x _ z
  have k : 0<Raw.moment (u n).m := (regulated (u n).m).hp
  have := mul_le_mul_of_nonneg_left z (le_of_lt (mul_pos dp k))
  grind

theorem admissible (w : ∀ i, Stripe (u i)) (hp : 0<H)
    {x : Nat → R} (xp : ∀ i, 0<x i) (rp : ∀ i, 0<r i)
    (i : ∀ n, (x n)^2*r n=(u n).e^2) (rz : ∀ n, r n=(u n).e*z n)
    (small : ∀ n, r n≤384) :
    ∃ (d : R) (B : Nat → R), 0<d ∧ Lim B (Raw.unit b c*(3*X)⁻¹*k) ∧
      Late (fun n => Energy (H+1) (w n).v⁻¹ (B n) (w n).d d (x n) (z n) (u n).e
        ((w n).cost b c P S Y U (r n))) := by
  obtain ⟨d,p,h⟩ := j.establishBounds f hp
  obtain ⟨B,l,e⟩ := j.scaledLoad b c k
  refine ⟨d,B,p,l,?_⟩
  apply h.imp
  rintro n ⟨a,o,y,g⟩
  have ep := mul_pos (u n).ep (u n).ep
  have u4 : 0<(u n).e^4 := by have := mul_pos ep ep;grind
  have bp : 0≤B n := by
    apply YLow.cancel u4
    rw [←e n,Semiring.mul_zero]
    exact le_of_lt (mul_pos (Raw.loadPos f.part (u n).m) f.part.kp)
  exact (w n).energy f.part (rp n) (by grind) bp p o a (g _ (le_of_lt (rp n)) (small n))
    (rz n) (xp n) (i n) y (e n)
#print axioms admissible
end Run
end Tip
end Correct
