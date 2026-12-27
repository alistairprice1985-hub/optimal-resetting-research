import DiskClip
import DiskModel
import HighPoly
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u : Nat → R} {F : Plane R} {C : R}

/-- Squared modulus of the function on Re z > 0. The relative growth
    exponent twelve is twice the modulus exponent six. -/
structure Tangent (F : Plane R) (Z C : R) : Prop where
  anchor : 0 < F Z 0
  size : 0 < C
  cont : ∀ x y, 0 < x → Cont F x y
  nn : ∀ x y, 0 < x → 0 ≤ F x y
  growth : ∀ x y, 0 < x → rad Z x y ≤ Z^2 → x^12*F x y ≤ C*Z^12*F Z 0

def cap (F : Plane R) (Z C : R) := 2^13*C*Z^25*F Z 0

def weighted (F : Plane R) : Plane R := fun x y => F x y*(rad 0 x y)^13

theorem Tangent.cap_pos (hz : 0 < Z) (h : Tangent F Z C) : 0 < cap F Z C :=
  mul_pos (mul_pos (mul_pos (Moments.power_pos (by grind) 13) h.size)
    (Moments.power_pos hz 25)) h.anchor

theorem Tangent.cap_bound (hz : 0 < Z) (h : Tangent F Z C)
    (p : 0 < x) (q : rad Z x y ≤ Z^2) : weighted F x y ≤ cap F Z C*x := by
  have l := h.growth x y p q
  have t : 0 < rad 0 x y := radPos (by grind)
  have s : rad 0 x y ≤ 2*Z*x := by unfold rad at *; grind
  have v := mul_le_mul_of_nonneg_left (Moments.pow_le t s 13) (h.nn x y p)
  have j := mul_le_mul_of_nonneg_left l (show 0 ≤ 2^13*Z^13*x by
    have := mul_pos (mul_pos (Moments.power_pos (show (0:R) < 2 by grind) 13)
      (Moments.power_pos hz 13)) p
    grind)
  unfold weighted cap
  rw [Moments.pow_mul_base,Moments.pow_mul_base] at v
  grind

noncomputable def tilt (F : Plane R) (Z C : R) := clip (cap F Z C) (weighted F)

theorem Tangent.tilt_eq (hz : 0 < Z) (h : Tangent F Z C) (p : 0 < x)
    (q : rad Z x y ≤ Z^2) : tilt F Z C x y = weighted F x y :=
  clip_eq p (h.cap_bound hz p q)

theorem Tangent.tilt_cont (hz : 0 < Z) (h : Tangent F Z C) (x y : R) :
    Cont (tilt F Z C) x y := by
  have p := h.cap_pos hz
  apply clip_cont (by grind)
  · intro i j hi
    exact mul_nonneg (h.nn _ _ hi) (High.pow_nn (radNN _ _ _) _)
  intro i j hi
  have reg : ∀ n : Nat, Cont (fun a b => (rad 0 a b)^n) i j := by
    intro n
    induction n with
    | zero => simp only [Semiring.pow_zero]; exact Cont.const _
    | succ n ih => simp only [Semiring.pow_succ _ n]; exact ih.mul (radCont _)
  exact (h.cont _ _ hi).mul (reg 13)

theorem Tangent.tilt_center (hz : 0 < Z) (h : Tangent F Z C) :
    tilt F Z C Z 0 = F Z 0*Z^26 := by
  have q : rad Z Z 0 ≤ Z^2 := by have := sq_nonneg (a:=Z); unfold rad; grind
  rw [h.tilt_eq hz hz q]
  unfold weighted rad; grind

theorem Tangent.tilt_edge (hz : 0 < Z) (h : Tangent F Z C) (q : rad Z x y = Z^2) :
    tilt F Z C x y ≤ 2^14*C*tilt F Z C Z 0 := by
  have e : tilt F Z C x y ≤ cap F Z C*x := by
    by_cases k : 0 < x
    · rw [h.tilt_eq hz k (by grind)]
      exact h.cap_bound hz k (by grind)
    have z := (rect hz (show rad Z x y ≤ Z^2 by grind)).1
    rw [show x = 0 by grind,tilt,clip_nonpos (le_refl _)]
    grind
  have v := (rect hz (show rad Z x y ≤ Z^2 by grind)).2.1
  have := mul_le_mul_of_nonneg_left v (show 0 ≤ cap F Z C by have := h.cap_pos hz; grind)
  rw [h.tilt_center hz]
  unfold cap at *
  grind

#print axioms Tangent.tilt_edge

end DiskProof
