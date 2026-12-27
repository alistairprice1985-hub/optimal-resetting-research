import RegSign
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
variable {d₀:Short.RI.Segment w₁ L K} (o:Short.RI.Solver d₀)

theorem leftTail (a:0≤r) : (d₀.tail (o.f r)).val 0=o.model.rho r := by
  rw [d₀.tailL,o.agrees a (o.f r) (o.equation r a one),jsym]
  rfl

theorem monotail (a:0≤r) (h:Inside L x) :
    (d₀.tail (o.f r)).val x≤o.model.rho r := by
  have hc := d₀.complete
  have s := rise hc ((d₀.tailD (o.f r)).scale hc (-1)) (le_refl _) h.1 h.2 (by
    intro t i j
    have z : Inside L t := ⟨i,le_trans j h.2⟩
    have := mul_nonneg (d₀.nn t z) (o.nn a z)
    grind)
  rw [leftTail o a] at s
  grind

theorem squeezeF (a:0≤r) (h:Inside L x) :
    1-r*(x*o.model.rho r)≤(o.f r).val x ∧ (o.f r).val x≤1 := by
  have hc := d₀.complete
  have s := (d₀.greenD (o.f r)).increment hc (le_refl _) h.1 h.2
    (x:=0) (y:=o.model.rho r) (by
      intro t i j
      have z : Inside L t := ⟨i,le_trans j h.2⟩
      exact ⟨o.tail_nn a z,monotail o a z⟩)
  rw [d₀.greenL] at s
  have := mul_le_mul_of_nonneg_left s.1 a
  have := mul_le_mul_of_nonneg_left s.2 a
  have : (o.f r).val x+r*(d₀.green (o.f r)).val x=1 := o.equation r a one x h
  grind

theorem densityBound (a:0≤r) (h:Inside L x) :
    w₁ x*(o.f r).val x≤K := by
  have := mul_le_mul_of_nonneg_left (squeezeF o a h).2 (d₀.nn x h)
  have := d₀.upper x h;grind

theorem cube (a:0≤r) : (o.model.rho r)^3≤3*K*o.model.loss r := by
  have hc := d₀.complete
  let X := d₀.tail (o.f r)
  have s := d₀.tailD (o.f r)
  have z := ((s.product s hc).product s hc).plus ((jd hc (regularC 1) X X).scale hc (3*K)) hc
  have v := rise hc z (le_refl _) (le_of_lt d₀.len) (le_refl _) (by
    intro t i j
    have := mul_le_mul_of_nonneg_right (densityBound o a ⟨i,j⟩) (sq_nonneg (a:=X.val t))
    unfold flux mult
    dsimp only [X] at *
    grind)
  dsimp only [X] at v
  rw [d₀.tailR,leftTail o a,jzero hc (regularC 1) (le_of_lt d₀.len)] at v
  change (o.model.rho r)^3≤3*K*J (fun _=>1) X X L
  unfold X;grind
end Contrast
