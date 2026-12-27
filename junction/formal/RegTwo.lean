import RegBridge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {L₁ L₂ H : R} {w₁ w₂ : R → R}
open Occ

/-- A single differentiable curve is selected by the spatial equations
and by every stopped generator law. Zero is a strict one-sided local
minimum and ties a positive rate for the global minimum. -/
def Two (b c L₁ L₂ H : R) (w₁ w₂ : R → R) :=
  Segment w₁ L₁ H ∧ Segment w₂ L₂ H ∧ ∃ M : R → Jet R, Curve M ∧
    (∀ r, 0 ≤ r → ∀ x, Mean (fun _ => 1) w₁ w₂ b c L₁ L₂ r x ↔ x=val M r) ∧
    (∀ r, 0 ≤ r → ∀ P, Law (fun _ => 1) w₁ w₂ b c L₁ L₂ r P → ∀ x,
      Expected P x ↔ x=val M r) ∧
    (∃ d, 0<d ∧ Coexist.RightSlope (val M) d) ∧
    (∀ r, 0 ≤ r → val M 0 ≤ val M r) ∧ ∃ r, 0<r ∧ val M r=val M 0

theorem two (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (p : Segment w₁ L₁ H) (q : Segment w₂ L₂ H) {f : R → R}
    (s : ∀ r, 0 ≤ r → Mean (fun _ => 1) w₁ w₂ b c L₁ L₂ r (f r))
    (u : ∃ d, 0<d ∧ Coexist.RightSlope f d)
    (v : ∀ r, 0 ≤ r → f 0 ≤ f r) (w : ∃ r, 0<r ∧ f r=f 0) :
    Two b c L₁ L₂ H w₁ w₂ := by
  have a : 0 < b^2+c^2 := by have := sq_nonneg (a:=b); have := mul_pos hl hl; grind
  obtain ⟨M,i,j,_⟩ := certified hc (unitDensity R) p q hb hl unit a
    (fixedCertificate hc (unitDensity R) hb hl unit)
  have g (r : R) (hr : 0 ≤ r) : f r=val M r := (j r hr _).mp (s r hr)
  refine ⟨p,q,M,i,j,?_,?_,?_,?_⟩
  · intro r hr P l x
    exact identification hc hb (le_of_lt hl) (le_of_lt p.len) (le_of_lt q.len) l
      ((j r hr _).mpr rfl)
  · obtain ⟨d,k,o⟩ := u
    refine ⟨d,k,?_⟩
    intro e he
    obtain ⟨t,y,z⟩ := o e he
    refine ⟨t,y,?_⟩
    intro r hr l
    rw [←g r (le_of_lt hr),←g _ (le_refl _)]
    exact z r hr l
  · intro r hr
    rw [←g _ hr,←g _ (le_refl _)]
    exact v _ hr
  obtain ⟨r,k,o⟩ := w
  refine ⟨r,k,?_⟩
  rw [←g _ (le_of_lt k),←g _ (le_refl _),o]

#print axioms two

end Short.RI
