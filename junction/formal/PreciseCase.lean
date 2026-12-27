import PreciseJoin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

open YLow (Jet)
variable {w₀ w₁ w₂ : R → R}
variable {U V P : R → Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable (model:Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)

def Geometry (K d e D:R) (i:Nat) :=
  (D=d ∧ d≤1) ∨ (D=e ∧ e≤1) ∨
  (∃ k:Nat,D=1+(k:R) ∧ K≤2^i ∧ (Allowed d K k ∨ Allowed e K k))

variable [Euclidean R]
include model
theorem decideSide (hc:CompleteUnit R) (hk:1≤K)
    (hr:0<r) (w:1≤K*r) (j:2*(φ₁ r+φ₂ r)=3) (eq:Z^2=K*r) (hz:1≤Z)
    (cut:1024000*s=1) (choice:Geometry K d e D i) :
    (Good s K D U ∨ Good s K D V) ∨
      (1≤D ∧ K≤2^i ∧ Bridge.Long F n K Z 200000 D) := by
  obtain ⟨_,_,_,pl,pr⟩:=model.solution.1.lengths
  rcases choice with ⟨rfl,a⟩|⟨rfl,a⟩|⟨k,rfl,kt,t⟩
  · exact Or.inl (Or.inl (short hc hk cut model.behind a pl))
  · exact Or.inl (Or.inr (short hc hk cut model.other a pr))
  have v:=cast_nn (R:=R) k
  by_cases g : (Allowed d K k ∧ Mode d (K⁻¹*s) w₁) ∨ (Allowed e K k ∧ Mode e (K⁻¹*s) w₂)
  · exact Or.inr ⟨by grind,kt,model.slow hc hk hr w j eq hz (le_refl _) (le_refl _) cut g n⟩
  left
  rcases t with a|a
  · exact Or.inl (gapped hc hk cut model.behind a (fun h=>g (.inl ⟨a,h⟩)))
  exact Or.inr (gapped hc hk cut model.other a (fun h=>g (.inr ⟨a,h⟩)))
#print axioms decideSide

end Prism.Precision
