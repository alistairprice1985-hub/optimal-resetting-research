import TwinPath
import TwinLoad
import JunctionLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}
open YLow Short.RI Short.Vol Optical.Taper
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R} {hc : CompleteUnit R}

open Arbor Prism.JunctionLink

def Physical (hc : CompleteUnit R) (b p:R) (f:R → R) : Prop :=
  ∃ L:R, 4*L=p ∧ ∃ m : Medium (fun _ => 1) (fun _ => (100000000:R)^2)
    (fun _ => (200000000:R)^2) b b (10*L) L ((200000000:R)^2), Result m hc f

theorem format (e₀ : Switch.BM.Exponential E)
    -- Upper and lower segment loads in the scaled coordinate.
    {i₀ : Segment (fun _ => (100000000:R)^2) (10*L) K}
    {j₀ : Segment (fun _ => (200000000:R)^2) L K}
    (x₀ : Solver i₀) (y₀ : Solver j₀) (l : 4*L=p)
    (vp : 0<v) :
    v*Short.val (Short.profile P₀ T₀ V₀ W₀ x₀.model.X y₀.model.X) (rate v) =
      combo v (P₀ (rate v)).v (T₀ (rate v)).v (2*(V₀ (rate v)).v) (4*(W₀ (rate v)).v)
        (tan E (5*(p*v))) (tan E (p*v)) := by
  have t := speedId v
  have u := congrArg (fun a:R => a*L) t
  have k := congrArg (fun a:R => a*v) l
  have a := scalarLoad e₀ x₀ (by grind) vp (show 100000000*speed v*(10*L)=5*(p*v) by grind)
  have j := scalarLoad e₀ y₀ (by grind) vp (show 200000000*speed v*L=p*v by grind)
  have x₁ : v*x₀.model.rho (rate v)=5000000000000000*tan E (5*(p*v)) := by
    have := congrArg (fun z:R => z*x₀.model.rho (rate v)) t;grind
  have y₁ : v*y₀.model.rho (rate v)=10000000000000000*tan E (p*v) := by
    have := congrArg (fun z:R => z*y₀.model.rho (rate v)) t;grind
  exact combine x₁ y₁ _ _ _ _

theorem physical (e₀ : Switch.BM.Exponential E)
    (d₀ : Robust.Route hc b b C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (j : Admissible p) :
    ∃ f:R → R, Physical hc b p f ∧
      Data E (fun v => (P₀ (rate v)).v) (fun v => (T₀ (rate v)).v)
        (fun v => 2*(V₀ (rate v)).v) (fun v => 4*(W₀ (rate v)).v) p f := by
  obtain ⟨L,eq⟩ : ∃ L:R, 4*L=p := ⟨p/4,divSolve (by grind) _⟩
  have pp := j.pos
  have i := flat hc (show 0<10*L by grind) (show 1≤(100000000:R)^2 by grind)
    (show (100000000:R)^2≤200000000^2 by grind)
  have a := flat hc (show 0<L by grind) (show 1≤(200000000:R)^2 by grind) (le_refl _)
  obtain ⟨x⟩ := solverExists i
  obtain ⟨y⟩ := solverExists a
  let f := Short.val (Short.profile P₀ T₀ V₀ W₀ x.model.X y.model.X)
  have m : Medium (fun _ => 1) (fun _ => (100000000:R)^2) (fun _ => (200000000:R)^2)
      b b (10*L) L ((200000000:R)^2) :=
    ⟨⟨Robust.unitDensity,i.speed,a.speed⟩,⟨fun _ _ => by grind,i.upper,a.upper⟩,
      le_of_lt d₀.first,d₀.last,d₀.unit,le_of_lt i.len,le_of_lt a.len⟩
  have res : Result m hc f := ofSpatial hc m
    (fun _ l => solution x y hc (le_of_lt d₀.first) d₀.last d₀.unit d₀.path d₀.match₀ l)
  have z := d₀.match₀.factors
  have d := Short.Curve.mean d₀.match₀.mean.toCurve z.s.toCurve z.v.toCurve z.w.toCurve
    x.model.smooth y.model.smooth
  refine ⟨f,⟨L,eq,m,res⟩,⟨_,d.diff⟩,res.grows,?_,fun _ vp => format e₀ x y eq vp⟩
  have u := d₀.unit
  have e := congrArg (fun z:R => z*L) u
  have rr : rate (0:R)=0 := by have := rateId (0:R);grind
  unfold f
  rw [d₀.match₀.regZero hc d₀.path,mass x,mass y,rr,d₀.match₀.regOrigin hc d₀.path.full]
  grind
#print axioms physical
end Twin
