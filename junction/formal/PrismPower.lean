import PrismFourth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {α : Nat → R}

theorem powerBound (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : Realizes α U)
    (l : 0<t) (q : t≤r) (hs : 0<s) (a : 1≤A) (h : t≤A*s)
    (g : r*(U r).d≤4*(U r).v) : (U t).v≤5*A^4*(U s).v := by
  let D := (r^4)⁻¹*(4*t^4)
  have hr := lt_of_lt_of_le l q
  have y := Moments.power_pos hr 4
  have j : 0≤D := le_of_lt (mul_pos (inv_pos_iff.mpr y)
    (show 0<4*t^4 by have := Moments.power_pos l 4; grind))
  have k : r^4*D=4*t^4 := by
    unfold D
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show r^4≠0 by grind),Semiring.one_mul]
  have nt := le_of_lt l
  have nr := le_of_lt hr
  have ns := le_of_lt hs
  have b := Short.Taylor.combine hc (p.pos nt) (p.pos nr) (u.val t nt) (u.val r nr) j
  have sign : ∀ i,0≤term α t i+D*term α r i := by
    intro i
    have := p.pos nt i
    have := mul_nonneg j (p.pos nr i)
    grind
  have d : ∀ i,0≤dterm α r i := fun i => mul_nonneg (p.nn i) (md_bound nr i).1
  have v := High.transferSum (a:= -(r^4)) (b:=5*r^4*A^4) (c:=t^4*r)
    sign (p.pos ns) d b (u.val s ns) (unshift (u.grad r nr)) (by
      intro i
      have e := mul_le_mul_of_nonneg_left (fourth l q hs a h i) (p.nn i)
      rw [Semiring.mul_assoc (t^4) r,weightedMD]
      have := congrArg (fun z => z*term α r i) k
      unfold term at *
      grind)
  have := mul_le_mul_of_nonneg_left g (High.pow_nn nt 4)
  have := congrArg (fun z => z*(U r).v) k
  apply (mul_le_mul_iff_of_pos_left y).mp
  grind

#print axioms powerBound

end Prism
