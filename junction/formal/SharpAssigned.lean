import PlaceBand
import SharpPlant
import ContactValue
import TaperSet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

open Prism.JunctionLink Arbor
variable {qs:List R}

def Assigned (j : Boundary.Design R) (hc : CompleteUnit R) (b c L₁ L₂ K Z B t x y : R) (qs : List R) :=
  ∃ w v : R → R, j.accepts w ∧ j.accepts v ∧ ∃ g : Medium flat w v b c L₁ L₂ K,
    (∀ r, Global (physicalMean g hc) r ↔ r∈qs) ∧
    (∀ r,0≤r → B≤Z*physicalMean g hc r ∧ (B=Z*physicalMean g hc r ↔ r∈qs)) ∧
    Depth.Control Z B t x y qs (physicalMean g hc) ∧ Depth.Cap Z B t x y qs (physicalMean g hc)

theorem PlantedSharp.assign (hc : CompleteUnit R)
    (j : PlantedSharp mode b c L₁ L₂ K Z B d t n τ) (kp : 1≤K)
    (i : 0<b) (l : 0<c) (pz : 0<Z) (u : b+c=1)
    (a : ∃ x,x∈qs) (s : ∀ x,x∈qs → 0≤x)
    (w : ∀ r,r∈qs ↔ Marks d t n τ r)
    (ot : 0<t) (dp : 0<d) (oB : 0<B) (tiny : 32*d≤1)
    (dim : 2≤(n:R)) (size : n=2*qs.length)
    (hd : 0<δ) (node : Nodes (band d n) δ τ n) (pairs : PairedList (rate t d) qs τ) :
    Assigned mode hc b c L₁ L₂ K Z B t (rate t d (-δ)) (rate t d δ) qs := by
  obtain ⟨v₁,v₂,s₁,s₂,a₁,a₂,M,r,h,bonus⟩:=j
  let g : Medium flat v₁ v₂ b c L₁ L₂ K :=
    ⟨⟨uniform R,s₁.speed,s₂.speed⟩,⟨fun _ _ => kp,s₁.upper,s₂.upper⟩,
      le_of_lt i,l,u,le_of_lt s₁.len,le_of_lt s₂.len⟩
  have q:=canonical hc g
  have z (x : R) (p : 0≤x) : Floor Z B (physicalMean g hc) x (x∈qs) := by
    have e:=(q.spatial _ p _).mp (r x p)
    unfold Floor
    rw [←e,w x]
    exact h x p
  refine ⟨v₁,v₂,a₁,a₂,g,exactSet pz a s z,z,?_⟩
  have result (v:R) (v₁:rate t d (-δ)<v) (v₂:v<rate t d δ) :
      B*t*Depth.prod qs v ≤ 768*(32*t)^(2*qs.length)*(Z*physicalMean g hc v-B) ∧
      t^(2*qs.length)*(Z*physicalMean g hc v-B)≤8*B*t*(13+32*((2*qs.length:Nat):R))*Depth.prod qs v:=by
    obtain ⟨y,b₀,j₀,rfl⟩:=inBand hc (by grind : 1≤(n:R)) (le_of_lt dp) tiny ot hd node.small v₁ v₂
    have step : patch y:=by
      have :=mul_le_mul_of_nonneg_left dim node.left
      have :=node.small
      unfold patch;grind (ematch := 0)
    have e:=(q.spatial _ (le_of_lt (bandRate (le_of_lt dp) ot b₀)) _).mp
      (r _ (le_of_lt (bandRate (le_of_lt dp) ot b₀)))
    rw [←e]
    exact ⟨Depth.value ot oB step pairs node size dim (bonus y step).1,
      Depth.capValue ot oB step pairs node size dim (bonus y step).2⟩
  exact ⟨fun v i j => (result v i j).1,fun v i j => (result v i j).2⟩


#print axioms PlantedSharp.assign

end Optical.Taper.Fixed
