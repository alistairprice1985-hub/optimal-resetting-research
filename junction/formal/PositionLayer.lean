import PositionPatch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace Position
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

variable {w' g' : R → R} {Z' : Nat → R} {N ϕ ϑ ξ ζ ι κ L₁ L₂ B₁ B₂ a₁ a₂ τ : R}

/-- A stack with its terminal part at the cap. -/
noncomputable def layer (Z : Nat → R) (N B a K : R) (k : Nat) (θ : Nat → R) (x:R) :=
  stack Z N B k θ x+(K-B)*stepAt (2*a) x

variable (p : Scales k a B q N Z)

theorem core (x₀ : x≤2*a) : layer Z N B a K k θ x=stack Z N B k θ x := by
  unfold layer stepAt
  rw [if_neg (by grind)]
  grind

include p

theorem tail (l : 2*a<x) : layer Z N B a K k θ x=K := by
  have e (i:Nat) (_ : i<k) (t : Hit Z N i x) : False:=by
    have :=p.span t;have :=p.bound i;have :=p.left;grind
  unfold layer stack stepAt
  rw [if_pos l,p.absent e]
  grind

theorem layerBox (cap : B≤K) (t : Brouwer.Box k θ) (x:R) :
    1≤layer Z N B a K k θ x ∧ layer Z N B a K k θ x≤K := by
  by_cases l : x≤2*a
  · rw [core l]
    have :=p.box t x;grind
  rw [tail p (by grind : 2*a<x)]
  have :=p.speed;grind

theorem layerSegment (hc : CompleteUnit R) (lp : 0<L) (cap : B≤K) (t : Brouwer.Box k θ) :
    Segment (layer Z N B a K k θ) L K :=
  ⟨hc,lp,⟨ofBV (plusBV (stackBV _ _ _ _ _ _) (scaleBV _ (stepBV _ _))),
    fun x _ => (layerBox p cap t x).1⟩,fun x _ => (layerBox p cap t x).2⟩

theorem layerLip (cap : B≤K) : SoftBarrier.Lipschitz k K (layer Z N B a K k) := by
  intro θ η d l u x
  have :=mul_le_mul_of_nonneg_right cap l
  have :=p.lipschitz l u x
  unfold layer;grind

#print axioms layerSegment
#print axioms layerLip

end Position
