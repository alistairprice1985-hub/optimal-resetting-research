import Coexist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem Cont.position {Y : R} : Cont Y (fun y _ => y) := by
  intro y r _ _ e ep
  exact ⟨e,ep,fun _ _ _ _ a b _ _ => ⟨a,b⟩⟩

theorem reciprocal {x y e : R} (a : 1 ≤ x) (b : 1 ≤ y) (p : 0 < e)
    (l : x-e < y) (u : y < x+e) : x⁻¹-e < y⁻¹ ∧ y⁻¹ < x⁻¹+e := by
  have i := mul_pos (show 0 < x by grind) (show 0 < y by grind)
  have m : 1 ≤ x*y := by
    have := mul_le_mul_of_nonneg_left b (show 0 ≤ x by grind)
    grind
  have n := mul_le_mul_of_nonneg_left m (le_of_lt p)
  have f := congrArg (· * y) (Field.inv_mul_cancel (show x ≠ 0 by grind))
  have g := congrArg (· * x) (Field.inv_mul_cancel (show y ≠ 0 by grind))
  constructor <;> apply (mul_lt_mul_iff_of_pos_right i).mp <;> grind

theorem Cont.recip {Y : R} {f : R → R → R} (u : Cont Y f)
    (h : ∀ y r, Inside Y y → 0 ≤ r → 1 ≤ f y r) :
    Cont Y (fun y r => (f y r)⁻¹) := by
  intro y r hy hr e ep
  obtain ⟨d,dp,w⟩ := u y r hy hr e ep
  refine ⟨d,dp,?_⟩
  intro z s hz hs p q t m
  obtain ⟨u1,u2⟩ := w z s hz hs p q t m
  exact reciprocal (h y r hy hr) (h z s hz hs) ep u1 u2

namespace Pole
open Series
def arm (m : R) (p : R → R) : Series R :=
  ⟨fun _ => m, fun y => -m*p y, fun y r => m*(p y*p y)*(1+r*p y)⁻¹⟩

variable {m Y y r : R} {p : R → R}

theorem good (m : R) (u : Cont Y (fun y _ => p y)) (nn : ∀ y, Inside Y y → 0 ≤ p y) :
    Good Y (arm m p) := by
  have inv := ((Cont.const 1).add (Cont.rate.mul u)).recip (by
    intro y r hy hr
    have := mul_nonneg hr (nn y hy)
    grind)
  exact ⟨Cont.const m,(Cont.const (-m)).mul u,((Cont.const m).mul (u.mul u)).mul inv⟩

theorem sec (m : R) (p : R → R) (y : R) : (arm m p).sec y 0 = m*(p y)^2 := by
  simp only [arm,Semiring.zero_mul,Semiring.add_zero,Semiring.pow_two]
  have e := Field.inv_mul_cancel (show (1:R) ≠ 0 by grind)
  rw [show (1:R)⁻¹ = 1 by grind]
  grind

theorem pole (m : R) (p : R → R) (hp : 0 ≤ p y) (hr : 0 ≤ r) :
    (arm m p).atR y r = m*(1+r*p y)⁻¹ := by
  let B := 1+r*p y
  have i : B ≠ 0 := by unfold B; have := mul_nonneg hr hp; grind
  have g := Field.mul_inv_cancel i
  have := congrArg (· * (m*(1-r*p y))) g
  unfold B at *
  simp only [arm,atR,gap]
  grind

theorem spectral (hm : 0 < m) (hp : 0 ≤ p y) (hr : 0 ≤ r) :
    Stieltjes m (p y) r ((arm m p).atR y r) := by
  intro A B C h
  have i := h _ hp
  rw [pole _ _ hp hr]
  have j : 0 < 1+r*p y := by have := mul_nonneg hr hp; grind
  have k := mul_le_mul_of_nonneg_right i (le_of_lt hm)
  have := congrArg (· * (C*m)) (Field.inv_mul_cancel (show 1+r*p y ≠ 0 by grind))
  apply (mul_le_mul_iff_of_pos_right j).mp
  grind

def path (a b c : R) : Series R := ⟨fun _ => a, fun _ => b,fun _ _ => c⟩
theorem pathGood (a b c : R) : Good Y (path a b c) :=
  ⟨Cont.const _,Cont.const _,Cont.const _⟩
theorem pathLow (a b c : R) (hc : 0 ≤ c) (y r : R) : a+r*b ≤ (path a b c).atR y r := by
  have := mul_nonneg (sq_nonneg (a:=r)) hc
  simp only [path,atR,gap]
  grind
end Pole
end Coexist
