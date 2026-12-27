import SoftBarrierTune
import SoftBarrierTail

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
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

open Brouwer Ripple

/-- A positive margin before retuning. These are bounds for a whole cube,
not only for one profile at which all minima happen to be tied. -/
structure Margin (Z : Nat → R) (B : R) (k : Nat) (q T δ : R) (θ : Nat → R) (f : R → R) : Prop where
  high : ∀ r, 0≤r → Quiet Z B k θ r → T+δ<f r ∧ q*T+δ<f r
  dip : ∀ i, i<k → θ i=1 → ∃ r, Within Z B i r ∧ f r+δ<T

theorem transfer (p : Bands Z B k) (v : Margin Z B k q T δ θ f)
    (g₀ : ∃ g, Short.D F g) (t : Tail F)
    (c₀ : ∀ r, 0≤r → r≤384 → f r-F r≤δ ∧ F r-f r≤δ) :
    Surface Z B k q T θ F := by
  have wall (r : R) (l : 0≤r) (u : r≤384) (h : Quiet Z B k θ r) :
      T<F r ∧ q*T<F r := by
    have := v.high _ l h
    have := (c₀ _ l u).1
    grind
  refine ⟨g₀,?_,?_⟩
  · intro r l a
    by_cases h : r≤384
    · exact wall _ l h a
    have j : Quiet Z B k θ 384 := by
      intro i v x
      have := p.under v
      have := x.2
      grind
    have := wall _ (by grind) (le_refl _) j
    have := t _ (by grind : 384<r)
    grind
  intro i h y
  obtain ⟨r,l,e⟩ := v.dip i h y
  refine ⟨r,l,?_⟩
  have hr := lt_trans (level_pos p.kp (p.pos _)) l.1
  have mr := lt_of_lt_of_le l.2 (p.under h)
  have := (c₀ _ (le_of_lt hr) (by grind)).2
  grind

/- The two arms are restrictions of the same density. Approximate on
their common extension [0,X+Y] to preserve this condition. -/
variable {U₀ : (Nat → R) → R → R}

def Lipschitz (k : Nat) (K : R) (U₀ : (Nat → R) → R → R) :=
  ∀ {θ η : Nat → R} {d : R}, 0≤d → Near k d θ η → ∀ x, U₀ θ x-U₀ η x≤K*d

theorem primitive (hc : CompleteUnit R) (z : 0<L) (h : 0<K) (t : Lipschitz k K U₀)
    (m : ∀ θ, Box k θ → Segment (U₀ θ) L K) :
    Bern.UniformOn k (Box k) L (fun θ => I (U₀ θ)) := by
  letI : Bridge.Euclidean R := Classical.choice (Bridge.metric hc)
  apply Boundary.primitiveStable z m
  intro θ l e r
  obtain ⟨d,u,a⟩ := splitTol r h
  refine ⟨d,u,?_⟩
  intro η j p x _
  have := t (le_of_lt u) p x
  have := t (le_of_lt u) p.symm x
  grind

/-- Approximate the family first and solve the resulting box problem second. -/
theorem install (design : Boundary.Design R) (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (x : 0<X) (y : 0<Y) (h : 1≤K) (d : 0<δ) (bands : Bands Z B k)
    (m : ∀ θ, Box k θ → Segment (U₀ θ) (X+Y) K) (l : Lipschitz k K U₀)
    (s : ∀ θ, Box k θ → ∀ f, Readout (U₀ θ) X Y K P₀ T₀ V₀ W₀ f →
      Margin Z B k q T δ θ f) :
    ∃ w F, design.accepts w ∧ Physical hc b c X Y K w F ∧ Ridge k q F := by
  have h₀ : 0<K := by grind
  have z : 0<X+Y := by grind
  obtain ⟨H,u,c₀⟩ := controlled p x y h₀
  obtain ⟨e,ep,eq⟩ := splitTol d u
  have a := primitive hc z h₀ l m
  obtain ⟨U₁,c₁,t₁⟩ := design.approximate hc z h₀ ep m (fun _ j => a.scalar j)
  obtain ⟨Φ,f₀⟩ := family p x y h m
  obtain ⟨Ψ,g₀⟩ := family p x y h (fun θ t => (t₁ θ t).1)
  have v := motion u c₀ (fun θ t => (g₀ θ t).1) c₁
  have surface (θ : Nat → R) (l : Box k θ) : Surface Z B k q T θ (Ψ θ) := by
    have i := (f₀ θ l).1
    have j := (g₀ θ l).1
    have e₀ := (t₁ θ l).2.2
    refine transfer bands (s θ l _ i) j.diff (g₀ θ l).2.1 ?_
    intro r l t
    rw [←eq]
    exact ⟨c₀ i j (le_of_lt ep) e₀ l t, c₀ j i (le_of_lt ep) (reverse e₀) l t⟩
  obtain ⟨θ,l,r⟩ := tune hc bands surface v
  exact ⟨_,_,(t₁ θ l).2.1,(g₀ θ l).2.2,r⟩

#print axioms transfer
#print axioms install
end SoftBarrier
