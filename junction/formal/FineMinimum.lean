import FineSlide
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Brouwer (Box Scalar Near)
variable {Ψ : (Nat → R) → R → R} {μ₀ : (Nat → R) → R}
variable {κ₀ : (Nat → R) → Nat → R}

theorem scalarMin (hc : CompleteUnit R) (p : 0<a) (q₁ : 0<B)
    (s : ∀ θ,Box k θ → Slide (Ψ θ) B)
    (c₀ : ∀ r,0<r → Scalar k (Box k) (fun θ => Ψ θ r))
    (o : ∀ θ,Box k θ → Lowest (Ψ θ) a b (μ₀ θ)) :
    Scalar k (Box k) μ₀ := by
  intro θ t ε u
  obtain ⟨x,i,j,l,v⟩:=o θ t
  obtain ⟨d,d₀,m⟩:=c₀ x (lt_of_lt_of_le p i) θ t ε u
  let e:=((2:R)⁻¹)*ε
  have eq : 2*e=ε := by
    unfold e;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have pe : 0<e := by grind
  let h:=B⁻¹*e
  have j₀ : B*h=e:=by
    unfold h;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have ph : 0<h:=mul_pos (inv_pos_iff.mpr q₁) pe
  obtain ⟨n,t₀⟩:=Transient.arch hc _ (mul_pos (lt_of_lt_of_le p (le_trans i j)) (inv_pos_iff.mpr ph))
  have b₀:=mul_le_mul_of_nonneg_right (le_of_lt t₀) (le_of_lt ph)
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (show h≠0 by grind)] at b₀
  obtain ⟨δ,h₀,z⟩:=lowerFinite p q₁ ph j₀ pe s c₀ t v n
  obtain ⟨r,r₀,a₁,a₂⟩:=minDelta d₀ h₀
  refine ⟨r,r₀,?_⟩
  intro η y r₁
  obtain ⟨w,g,k₁,e₁,h₁⟩:=o η y
  have :=z η y (r₁.mono a₂) w g k₁ (by grind)
  have :=(m η y (r₁.mono a₁)).1
  have :=h₁ x i j
  grind (ematch := 0)
#print axioms scalarMin
end Fine

end Optical.Taper
