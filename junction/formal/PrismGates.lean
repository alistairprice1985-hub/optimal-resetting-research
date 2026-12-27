import PrismOffset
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.shift (hc : CompleteUnit R) (hr : 0<r)
    (q : Radial r (fun s => (T s).C)) : Radial r P := by
  have z := p₀.solution.1.lengths.2.2.1
  have C t (ht : 0<t) : (T t).C.v=1+t*(P t).v :=
    (combine hc z p₀.first p₀.second p₀.path ht).1.trans (p₀.law t ht).2.1
  have h := (p₀.path.launch hc zero_lt_one).1
  intro t i j
  have a := (p₀.law t i).1
  refine ⟨le_of_lt a,?_⟩
  by_cases l : r≤t
  · have u := offsetRatio hc h hr l (C r hr) (C t i)
    have k := mul_le_mul_of_nonneg_right (q t i j).2 (le_of_lt (p₀.law r hr).1)
    apply (mul_le_mul_iff_of_pos_left (h.pos r hr)).mp
    grind
  let κ := kernel hc p₀.path.density
  have u := seriesMono (p₀.offset hc p₀.path.density)
    (fun i => nn (κ.op.poly 0) (powerNN 1 0) (i+1) _ (endpoint zero_le_one))
    (le_of_lt i) (show t≤r by grind)
  have := mul_le_mul_of_nonneg_right
    (Moments.pow_le (zero_lt_one (R:=R)) (show (1:R)≤2 by grind) 64)
    (le_of_lt (p₀.law r hr).1)
  grind

theorem Physical.gates (hc : CompleteUnit R) (hr : 0<r) (eq : 2*(φ₁ r+φ₂ r)=3) :
    Radial r P ∧ Radial r (fun t => (T t).S) ∧
      Radial r (fun t => High.via (T₁ t) (T₂ t)) ∧
      Radial r (fun t => High.both (T₁ t) (T₂ t)) := by
  obtain ⟨a,b⟩ := p₀.path.profiles hc
  obtain ⟨c,d⟩ := p₀.first.profiles hc
  have z := (p₀.second.profiles hc).2
  have h := High.path (le_of_lt hr) (p₀.first.valid hc hr) (p₀.second.valid hc hr)
  obtain ⟨v,u,t⟩ := combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path hr
  refine ⟨p₀.shift hc hr (a.growth hr (a:=φ₁ r+φ₂ r+2) ?_ (by grind)),
    b.growth hr (a:=φ₁ r+φ₂ r+1) ?_ (by grind),
    (c.mul z).growth hr h.vu (by grind),(d.mul z).growth hr h.wu (by grind)⟩
  · unfold High.AtMost; rw [v,u]; exact h.cu
  rw [t]; exact h.su

#print axioms Physical.gates

end Prism
