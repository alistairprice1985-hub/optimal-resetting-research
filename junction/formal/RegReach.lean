import RegClassical
import AsymRevSharp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {d : Segment w₁ L₁ K₁} {e : Segment w₂ L₂ K₂}

theorem half (hc : CompleteUnit R) :
    I (I (fun _ : R => (1:R))) 1=1/2 := by
  have p := Pr.primitive (regularC (L:=(1:R)) 1) hc
  have q := p.parts p hc (endpoint zero_le_one)
  have z := p.ok.zero hc zero_le_one
  have h := p.increment hc (x:=1) (y:=1) (le_refl _) (zero_le_one (R:=R)) (le_refl _)
    (fun _ _ _ => ⟨le_refl _,le_refl _⟩)
  have u : I (fun _ : R => (1:R)) 1=1 := by grind
  simp only [Semiring.mul_one,u,z] at q
  have := Band.doubleHalf R
  grind

theorem unitDensity (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] : Density (1:R) (fun _ => 1) :=
  ⟨regularC 1,fun _ _ => le_refl _⟩

theorem reaches (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (p : Solver d) (q : Solver e) (hr : 0 ≤ r)
    (z : Asym.Reaches b c r (p.model.rho r) (q.model.rho r) x) :
    Mean (fun _ => 1) w₁ w₂ b c L₁ L₂ r x := by
  obtain ⟨l,f,g,u,v,k,t⟩ := z
  by_cases a : r=0
  · subst r
    have i : p.model.rho 0=d.mass := p.atZero
    have j : q.model.rho 0=e.mass := q.atZero
    have y := originMean hc (unitDensity R) d e hb hl unit
    rw [l rfl,i,j,←half hc]
    exact y
  apply convertMean (by grind : 0 < r)
  refine ⟨_,_,_,_,traceEdge k.left hc hb,traceEdge k.right hc (le_of_lt hl),
    k.initial,k.join,t,?_,?_⟩
  · rw [k.slope,←Semiring.mul_one (r*p.model.rho r)]
    exact p.leaf hr 1
  rw [k.flux,show g b+r*q.model.rho r*f b-g b=r*q.model.rho r*f b by grind]
  exact q.leaf hr _

#print axioms reaches

end Short.RI
