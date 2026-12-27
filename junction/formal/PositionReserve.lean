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

theorem lowerBill (s : Bounds b c r P S V W) (j : 0≤ρ) (i : 0≤σ) :
    c*ρ≤bill r P S V W ρ σ ∧ c*σ≤bill r P S V W ρ σ ∧
      b*c*r*ρ*σ≤bill r P S V W ρ σ := by
  have u:=mul_le_mul_of_nonneg_right (show c≤S by
    have:=s.left;have:=s.unit;have:=s.path;grind) j
  have v:=mul_le_mul_of_nonneg_right s.bend i
  have z:=mul_le_mul_of_nonneg_right s.cross (mul_nonneg (mul_nonneg s.rate j) i)
  have p:=mul_pos s.left s.last
  have :=mul_nonneg (le_of_lt s.last) j
  have :=mul_nonneg (le_of_lt s.last) i
  have :=mul_nonneg (le_of_lt p) (mul_nonneg (mul_nonneg s.rate j) i)
  have :=s.origin
  unfold bill
  grind (ematch := 0)

/-- If the response on the longer side is not mass-controlled,
the product term alone suffices. -/
theorem either (s : 0≤r) (_tp : 0<T) (tr : T*r≤1)
    (x₀ : 0≤x) (_y₀ : 0≤y) (f : T≤5*x ∨ 1≤5*r*x)
    (h : 1≤5*r*y) : T≤25*r*x*y := by
  rcases f with u|u
  · have :=mul_le_mul_of_nonneg_left h x₀;grind
  have m:=Robust.mul zero_le_one zero_le_one u h
  have j:0<r := by
    by_cases z:r=0
    · rw [z] at h;grind
    grind
  apply (mul_le_mul_iff_of_pos_left j).mp
  grind (ematch := 0)

theorem reserveCore (p : Bounds b c r P S V W) (j : 0<ρ) (i : 0<σ)
    (la : 0<a₁) (lb : 0<a₂) (tp : 0<T) (tr : T*r≤1)
    (a : T≤K*a₁^2) (d : T≤K*a₂^2)
    (cost : T*b≤K*a₁*a₂^2 ∨ T*b≤K*a₂*a₁^2)
    (l : K*a₁≤5*ρ ∨ 1≤5*r*a₁*ρ)
    (u : K*a₂≤5*σ ∨ 1≤5*r*a₂*σ) :
    T*b*c≤25*bill r P S V W ρ σ*a₁*a₂ := by
  obtain ⟨ll,rr,mid⟩:=lowerBill p (le_of_lt j) (le_of_lt i)
  have x:=le_of_lt (mul_pos la j)
  have y:=le_of_lt (mul_pos lb i)
  have cap:=le_of_lt (mul_pos la lb)
  have cp:=le_of_lt p.last
  have h (w:T≤25*r*(a₁*ρ)*(a₂*σ)) : T*b*c≤25*bill r P S V W ρ σ*a₁*a₂ := by
    have :=mul_le_mul_of_nonneg_left w (le_of_lt (mul_pos p.left p.last))
    have :=mul_le_mul_of_nonneg_right mid cap
    grind (ematch := 0)
  rcases cost with w|w
  · rcases u with v|v
    · have :=mul_le_mul_of_nonneg_right w cp
      have :=mul_le_mul_of_nonneg_right v (mul_nonneg cp cap)
      have :=mul_le_mul_of_nonneg_right rr cap
      have :=mul_pos (mul_pos tp p.left) p.last
      grind (ematch := 0)
    apply h
    apply either p.rate tp tr x y _ (by grind)
    rcases l with z|z
    · left;have :=mul_le_mul_of_nonneg_left z (le_of_lt la);grind
    right;grind
  rcases l with v|v
  · have :=mul_le_mul_of_nonneg_right w cp
    have :=mul_le_mul_of_nonneg_right v (mul_nonneg cp cap)
    have :=mul_le_mul_of_nonneg_right ll cap
    have :=mul_pos (mul_pos tp p.left) p.last
    grind (ematch := 0)
  have alt : T≤5*(a₂*σ) ∨ 1≤5*r*(a₂*σ) := by
    rcases u with z|z
    · left;have :=mul_le_mul_of_nonneg_left z (le_of_lt lb);grind
    right;grind
  have := either p.rate tp tr y x alt (by grind)
  apply h
  grind (ematch := 0)

#print axioms reserveCore

end Position
