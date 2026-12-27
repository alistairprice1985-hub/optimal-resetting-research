import TowerInverse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {F : Nat → R → R} {b : Nat → R} {δ c t x : R} {d k i : Nat}
structure Shape (F : Nat → R → R) (d : Nat) : Prop where
  pos : ∀ i,i≤d → 0<F i 0
  stop : ∀ i,d<i → ∀ x,F i x=0
  lower : ∀ i x,0≤x → F i 0≤F i x
namespace Shape
variable (h : Shape F d)
include h
theorem posAt (e : i≤d) (a : 0≤x) : 0<F i x := lt_of_lt_of_le (h.pos i e) (h.lower i x a)
theorem nn (i : Nat) (a : 0≤x) : 0≤F i x := by
  by_cases q : i≤d
  · exact le_of_lt (h.posAt q a)
  rw [h.stop i (by omega)]
  exact le_refl _
theorem push (u : 0<t) (v : 0<c) : Shape (line t c F) (d+1) := by
  constructor
  · intro j hj
    cases j with
    | zero => exact mul_pos (mul_pos (by grind) (h.pos 0 (by omega))) v
    | succ i =>
      have a := mul_pos (cast_pos (R:=R) i) (h.pos i (by omega))
      have e := mul_nonneg (show 0≤0+t by grind) (h.nn (i+1) (le_refl _))
      rw [line];exact mul_pos (by grind) v
  · intro j hj x
    cases j with
    | zero => omega
    | succ i => rw [line,h.stop (i+1) (by omega),h.stop i (by omega)];grind
  intro j x xp
  have a := mul_nonneg xp (h.nn j xp)
  have e := mul_le_mul_of_nonneg_left (h.lower j x xp) (le_of_lt u)
  cases j with
  | zero => rw [line,line];exact mul_le_mul_of_nonneg_right (by grind) (le_of_lt v)
  | succ i =>
    have q := mul_le_mul_of_nonneg_left (h.lower i x xp) (cast_nn (i+1))
    rw [line,line];exact mul_le_mul_of_nonneg_right (by grind) (le_of_lt v)
end Shape
theorem regular (hp : 0<δ) (hb : ∀ i,i<d → 0<b i) : Shape (jet b δ d) d := by
  induction d with
  | zero =>
    change Shape (one (R:=R)) 0
    constructor
    · intro i hi;rw [show i=0 by omega,one];exact zero_lt_one
    · intro i hi;cases i <;> first | omega | exact fun _ => rfl
    intro i x _;cases i <;> exact le_refl _
  | succ d ih =>
    have t := hb d (by omega)
    exact (ih (fun i hi => hb i (by omega))).push t (ip (by grind))
#print axioms regular
end Tower
