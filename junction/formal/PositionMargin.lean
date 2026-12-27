import PositionPrice
import PositionWall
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

namespace Plan
variable (p : Plan b c L₁ L₂ K T a₁ a₂ B₁ B₂ A)
include p

variable (v₁ : Scales k a₁ B₁ Q N Z) (v₂ : Scales k a₂ B₂ Q N Z')
include v₁ v₂

theorem dip
    (s : Bounds b c r P S V W)
    (o : Trace (layer Z N B₁ a₁ K k θ) L₁ K r ρ f g)
    (z : Trace (layer Z' N B₂ a₂ K k θ) L₂ K r σ w' g')
    (rp : 0<r) (sm : 4*r≤1) (cal : 4*B₁*r*N*(Z (i+1))^2=1)
    (i₀ : i<k) (t : Brouwer.Box k θ) (y : θ i=1) :
    N*bill r P S V W ρ σ≤64*A := by
  have v:=sameSample v₁ v₂ (p.link₁.trans p.link₂.symm) cal
  have h:=squaredTop v₁ p.less o i₀ t y cal
  have j:=squaredTop v₂ p.more z i₀ t y v
  rw [p.link₁] at h
  rw [p.link₂] at j
  have k₀ : N≤T := by
    have :=mul_le_mul_of_nonneg_right v₁.big (le_of_lt v₁.np)
    have :=v₁.deposit
    have :=v₁.big
    rw [←p.link₁]
    grind
  exact p.paid s rp sm o.positive z.positive v₁.np k₀ h j

theorem margin (d₀ : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (q₂ : 2≤q) (large : N=1024000*q) (d : 0<δ) (cut : 100*q*δ=A)
    (v : Brouwer.Box k θ)
    (w₀ : Readout (layer Z N B₁ a₁ K k θ) (layer Z' N B₂ a₂ K k θ)
      L₁ L₂ K P₀ T₀ V₀ W₀ f) :
    SoftBarrier.Margin Z B₁ k q (2*δ) δ θ f := by
  have :=mul_le_mul_of_nonneg_right q₂ (le_of_lt d)
  constructor
  · intro r l t
    obtain ⟨_,_,_,_,_,_,o,z,e⟩:=w₀.value r l
    have :=p.wall v₁ v₂ (d₀.bounds l) o z t
    rw [e]
    grind (ematch := 0)
  intro i i₀ y
  obtain ⟨r,j,m,s,h⟩:=v₁.sample i₀
  obtain ⟨_,_,_,_,_,_,o,z,e⟩:=w₀.value r (le_of_lt j)
  have w:=p.dip v₁ v₂ (d₀.bounds (le_of_lt j)) o z j s h i₀ v y
  refine ⟨r,m,?_⟩
  rw [e]
  have :=mul_pos (show 0<q by grind) d
  apply (mul_lt_mul_iff_of_pos_left (show 0<q by grind)).mp
  rw [large] at w
  grind (ematch := 0)

end Plan
#print axioms Plan.margin

end Position
