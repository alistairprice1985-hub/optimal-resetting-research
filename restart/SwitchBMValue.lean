import SwitchBMTrack
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {d ε u₀ v₀ : R}
open Switch.Design
variable {j i : Row R} {L T H δ : R} {js ks : List (Row R)} {X Y : Nat → R}
variable {cs : List R}
variable {B : Board R} {I : Type}
namespace Board
variable {P : (Nat → R) → R}


theorem valueEq (B : Board R) (l : 0<x) (v : 1≤z) (h : Cube X) :
    B.value z x X*(z*(1+B.extra x X))=B.num x X :=
  denom (mul_pos (by grind) (by have := (B.extraSmall l).1 _ h; grind))

theorem Track.le (t : Track B x P) (v : 1≤z) (h : Cube X) :
    0≤B.value z x X ∧ B.value z x X≤B.num x X ∧ B.value z x X≤3 := by
  have g := B.valueEq t.pos v h
  have d := (B.extraSmall t.pos).1 X h
  have l := t.bounds X h
  have q := B.tinyE
  have k : 1≤z*(1+B.extra x X) := by have := mul_nonneg (show 0≤z by grind) d.1; grind
  have r : 0≤B.value z x X := by
    apply (mul_le_mul_iff_of_pos_right (show 0<z*(1+B.extra x X) by grind)).mp; grind
  have := mul_le_mul_of_nonneg_left k r
  grind

def Near (B : Board R) (z : R) := 1≤z ∧ z≤1+B.ε

theorem Near.factor (v : Near B z) (l : 0<x) (h : Cube X) :
    0≤z*(1+B.extra x X)-1 ∧ z*(1+B.extra x X)-1≤5*B.ε := by
  have q := B.tinyE
  have a := (B.extraSmall l).1 _ h
  have k := mul_nonneg (show 0≤z by have := v.1; grind) a.1
  have := mul_le_mul_of_nonneg_right (show z≤2 by have := v.2; grind) a.1
  unfold Near at v; grind

theorem Track.close (t : Track B x P) (v : Near B z) (h : Cube X) :
    P X-15*B.ε≤B.value z x X ∧ B.value z x X≤P X+3*B.ε := by
  have g := B.valueEq t.pos v.1 h
  have d := t.le v.1 h
  have a := t.bounds _ h
  have q := v.factor t.pos h
  have := mul_le_mul_of_nonneg_right d.2.2 q.1
  grind

private theorem product (l : 0≤a) (u : a≤b) (h : -x≤q) (m : q≤x) (p : 0≤x) :
    -(b*x)≤a*q ∧ a*q≤b*x := by
  have := mul_le_mul_of_nonneg_left h l
  have := mul_le_mul_of_nonneg_left m l
  have := mul_le_mul_of_nonneg_right u p
  grind

theorem Track.slope (t : Track B x P) (v : Near B z) (p : Cube X) (q : Cube Y)
    (w : 0≤δ) (d : CloseAt X Y δ B.js) :
    -20*B.ε*δ≤B.value z x X-B.value z x Y-(P X-P Y) ∧
      B.value z x X-B.value z x Y-(P X-P Y)≤20*B.ε*δ := by
  have h := t.change X Y δ w d
  have a := B.valueEq t.pos v.1 p
  have b := B.valueEq t.pos v.1 q
  have r := t.le v.1 q
  have dp := v.factor t.pos p
  have j := (B.extraSmall t.pos).2 X Y δ w d
  have k := product dp.1 dp.2 (show -(2*δ)≤P X-P Y by grind) h.2.1 (by grind)
  have l : 0≤z ∧ z≤2 := by have := B.tinyE; unfold Near at v; grind
  have s : 0≤B.value z x Y*z := mul_nonneg r.1 l.1
  have u : B.value z x Y*z≤6 := by
    have := mul_le_mul_of_nonneg_right r.2.2 l.1; grind
  have y := product s u (show -(B.ε*δ)≤B.extra x X-B.extra x Y by grind)
    j.2 (mul_nonneg (le_of_lt B.ep) w)
  have e0 := mul_nonneg (le_of_lt B.ep) w
  have g := mul_nonneg dp.1 e0
  have c : 0<z*(1+B.extra x X) := by grind
  constructor <;> apply (mul_le_mul_iff_of_pos_right c).mp <;> grind

#print axioms Track.slope
end Board
end Switch.BM
