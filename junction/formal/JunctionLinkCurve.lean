import JunctionLinkBoundary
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
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

variable {C S A' B' : R → R → R} {T W : R → Jet R}
variable {σ : Density 1 w₀}

/-- A single nonnegative-axis curve. At zero the spatial equation
    determines the value. The positive-rate table is unconstrained there. -/
structure CurveData (g : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R)
    (F : R → Jet R) : Prop where
  curve : Curve F
  grows : ∀ r,0≤r → r≤24*val F r
  spatial : ∀ r,0≤r → ∀ x,Mean w₀ w₁ w₂ b c d e r x ↔ x=val F r
  table : ∀ r,0<r → val F r=g.meanTable hc 0 r

theorem physical (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K) :
    ∃ F,CurveData g hc F := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g.lengths
  obtain ⟨s,h₁,h₂⟩ := g.floor
  obtain ⟨X,p⟩ := arm hc l₁ h₁ g.ceiling.2.1
  obtain ⟨Y,q⟩ := arm hc l₂ h₂ g.ceiling.2.2
  obtain ⟨C,S,A,B,P,T,V,W,path₀,z⟩ := regPath hc s hb hl unit
  let M := profile P T V W X Y
  have v := z.factors
  have cv : Curve M := z.mean.toCurve.mean v.s.toCurve v.v.toCurve v.w.toCurve p.curve q.curve
  have m (r : R) (hr : 0≤r) : Mean w₀ w₁ w₂ b c d e r (val M r) :=
    solution p q hc hb hl unit path₀ z hr
  have y (r : R) (hr : 0≤r) (x : R) : Mean w₀ w₁ w₂ b c d e r x ↔ x=val M r :=
    ⟨fun a => only hc s p q hb hl unit hr a (m r hr),fun a => by rw [a]; exact m r hr⟩
  refine ⟨M,cv,?_,y,?_⟩
  · intro r hr
    have a := z.mean.growing _ hr
    have i := mul_nonneg (v.s.signs _ hr).1 (p.nn _ hr)
    have j := mul_nonneg (v.v.signs _ hr).1 (q.nn _ hr)
    have l := mul_nonneg (mul_nonneg (v.w.signs _ hr).1 (mul_nonneg hr (p.nn _ hr))) (q.nn _ hr)
    change r≤24*((P r).v+(T r).v*(X r).v+
      ((V r).v+(W r).v*(r*(X r).v))*(Y r).v)
    grind
  intro r hr
  exact ((y r (le_of_lt hr) _).mp ((g.solved hc).1.expected r hr)).symm

variable {hc : CompleteUnit R} {g₀ : Medium w₀ w₁ w₂ b c d e K}

theorem CurveData.law (h : CurveData g₀ hc F₀) (hr : 0≤r) {Q : R → Occ.Obs R → R}
    (law : Occ.Law w₀ w₁ w₂ b c d e r Q) :
    Occ.Expected Q x ↔ x=val F₀ r := by
  obtain ⟨hb,hl,_,l₁,l₂⟩ := g₀.lengths
  exact Occ.identification hc hb (le_of_lt hl) l₁ l₂ law ((h.spatial r hr _).mpr rfl)

def Global (f : R → R) (x : R) := 0≤x ∧ ∀ y,0≤y → f x≤f y

theorem Global.well (w : Global f x) : Well f x :=
  ⟨w.1,1,zero_lt_one,fun y a _ _ => w.2 y a⟩

theorem CurveData.attain (h : CurveData g₀ hc F₀) :
    ∃ x,Global (val F₀) x := h.curve.diff.attain hc h.grows

#print axioms physical
#print axioms CurveData.law
#print axioms CurveData.attain
end JunctionLink

end Prism
