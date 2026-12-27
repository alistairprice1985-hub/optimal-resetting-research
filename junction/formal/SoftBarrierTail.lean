import RobustNested
import ContrastFast

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust
namespace SoftBarrier
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

open Arbor Prism.JunctionLink

theorem restrict (d₀ : Segment w L K) (l : 0<X) (t : X≤L) : Segment w X K :=
  ⟨d₀.complete,l,d₀.speed.restrict t,fun _ a => d₀.upper _ ⟨a.1,le_trans a.2 t⟩⟩

/-- The upper cutoff is independent of the smoothing parameter. -/
def Tail (f : R → R) := ∀ r:R,384<r → f 384<f r

/-- Read a common profile on both arms, retaining the tail estimate. -/
theorem read (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (l : 0<X) (u : 0<Y) (h : 1≤K) (m : Segment w (X+Y) K) :
    ∃ f, Readout w X Y K P₀ T₀ V₀ W₀ f ∧ Tail f ∧ Physical hc b c X Y K w f := by
  have i := restrict m l (by grind : X≤X+Y)
  have j := restrict m u (by grind : Y≤X+Y)
  obtain ⟨x⟩ := solverExists i
  obtain ⟨y⟩ := solverExists j
  have z := p.match₀.factors
  have d := Short.Curve.mean p.match₀.mean.toCurve z.s.toCurve z.v.toCurve z.w.toCurve
    x.model.smooth y.model.smooth
  have v : Medium (fun _ => 1) w w b c X Y K :=
    ⟨⟨unitDensity,i.speed,j.speed⟩,⟨fun _ _ => h,i.upper,j.upper⟩,
      le_of_lt p.first,p.last,p.unit,le_of_lt l,le_of_lt u⟩
  refine ⟨Short.val (Short.profile P₀ T₀ V₀ W₀ x.model.X y.model.X),
    ⟨⟨_,d.diff⟩,?_⟩, ?_, v, ofSpatial hc v (fun _ a =>
      Short.RI.solution x y hc (le_of_lt p.first) p.last p.unit p.path p.match₀ a)⟩
  · intro r j₀
    exact ⟨_,_,_,_,_,_,trace x j₀,trace y j₀,rfl⟩
  intro r a
  obtain ⟨s,t⟩ := Correct.fastBoth hc p.path p.match₀
  have e := Contrast.fastLast hc p.path p.match₀
  exact d.diff.strict hc (by grind) a
    (fun _ lt _ => Correct.anchor hc x y p.match₀.mean z.s z.v z.w s t e (le_of_lt lt))

variable {U₀ : (Nat → R) → R → R}

/-- Read the complete cube, without requiring data outside the parameter set. -/
theorem family (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (l : 0<X) (u : 0<Y) (h : 1≤K)
    (m : ∀ θ, Brouwer.Box k θ → Segment (U₀ θ) (X+Y) K) :
    ∃ Φ : (Nat → R) → R → R, ∀ θ, Brouwer.Box k θ →
      Readout (U₀ θ) X Y K P₀ T₀ V₀ W₀ (Φ θ) ∧ Tail (Φ θ) ∧ Physical hc b c X Y K (U₀ θ) (Φ θ) := by
  have a (θ : Nat → R) : ∃ f, Brouwer.Box k θ →
      Readout (U₀ θ) X Y K P₀ T₀ V₀ W₀ f ∧ Tail f ∧ Physical hc b c X Y K (U₀ θ) f := by
    by_cases t : Brouwer.Box k θ
    · obtain ⟨f,v⟩ := read p l u h (m θ t)
      exact ⟨f,fun _ => v⟩
    exact ⟨fun _ => 0,fun g => False.elim (t g)⟩
  exact ⟨fun θ => Classical.choose (a θ),fun θ => Classical.choose_spec (a θ)⟩

#print axioms family
end SoftBarrier
