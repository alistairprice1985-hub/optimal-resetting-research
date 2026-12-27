import PositionRead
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

open SoftBarrier
/-- A uniform bound on the change in the transfer at bounded rate. -/
theorem price (z : Bounds b c r P S V W) (u : r≤384)
    (s₀ : S≤C) (v₀ : V≤C) (w₀ : W≤C) (j : 0≤e)
    (p : 0≤x) (i : x≤X*K) (l : 0≤σ) (t₀ : σ≤Y*K)
    (a : ρ-x≤e) (d₁ : σ-y≤e) :
    bill r P S V W ρ σ-bill r P S V W x y ≤ C*(2+384*(X+Y)*K)*e := by
  have sn : 0≤S := le_trans zero_le_one z.path
  have cp := z.last
  have vn := le_trans (le_of_lt cp) z.bend
  have wn := le_trans (le_of_lt (mul_pos z.left cp)) z.cross
  have j₀ := le_trans (mul_le_mul_of_nonneg_left a sn) (mul_le_mul_of_nonneg_right s₀ j)
  have j₁ := le_trans (mul_le_mul_of_nonneg_left d₁ vn) (mul_le_mul_of_nonneg_right v₀ j)
  have u₀ := mul_nonneg wn z.rate
  have h := Robust.mul wn z.rate w₀ u
  have j₂ := le_trans (mul_le_mul_of_nonneg_left a (mul_nonneg u₀ l))
    (mul_le_mul_of_nonneg_right (Robust.mul u₀ l h t₀) j)
  have j₃ := le_trans (mul_le_mul_of_nonneg_left d₁ (mul_nonneg u₀ p))
    (mul_le_mul_of_nonneg_right (Robust.mul u₀ p h i) j)
  unfold bill
  grind (ematch := 0)

variable (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
include p

theorem bound :
    ∃ C:R, 0<C ∧ ∀ r:R, 0≤r → r≤384 →
      (T₀ r).v≤C ∧ (V₀ r).v≤C ∧ (W₀ r).v≤C := by
  have m := p.match₀.factors
  have j := (m.s.diff.add m.v.diff).add m.w.diff
  obtain ⟨t,l,u,v⟩ := ((Short.D.const 0).sub j).minimum hc (le_refl 0)
    (by grind : (0:R)<384)
  have a := m.s.signs _ l
  have h := m.v.signs _ l
  have y := m.w.signs _ l
  refine ⟨1+(T₀ t).v+(V₀ t).v+(W₀ t).v,by grind,?_⟩
  intro r k f₀
  have := v r k f₀
  have := m.s.signs _ k;have := m.v.signs _ k;have := m.w.signs _ k
  grind

def Control (X Y K H : R) (P T V W : R → Jet R) :=
  ∀ {w v U J f F : R → R} {e r : R}, Readout w v X Y K P T V W f →
    Readout U J X Y K P T V W F → 0≤e → nearWeight X e w U → nearWeight Y e v J →
    0≤r → r≤384 → f r-F r≤H*e

theorem controlled (l : 0<X) (u : 0<Y) (m : 0<K) :
    ∃ H:R, 0<H ∧ Control X Y K H P₀ T₀ V₀ W₀ := by
  obtain ⟨C,j,t₀⟩ := Position.bound p
  have a₀ : 0<(X+Y)*K := mul_pos (by grind) m
  refine ⟨C*(2+384*(X+Y)*K),mul_pos j (by grind),?_⟩
  intro w w' U J f F e r v z y a aa hr t
  obtain ⟨ρ,σ,_,_,_,_,i,k,d⟩ := v.value r hr
  obtain ⟨x,y,_,_,_,_,i',k',d'⟩ := z.value r hr
  rw [d,d']
  obtain ⟨g,h,s⟩ := t₀ r hr t
  apply Position.price (p.bounds hr) t g h s ‹0≤e› (le_of_lt i'.positive) i'.size
    (le_of_lt k.positive) k.size
  · exact compare i i' (fun z₂ j₂ => (a _ j₂).2)
  exact compare k k' (fun z₂ j₂ => (aa _ j₂).2)

#print axioms controlled

end Position
