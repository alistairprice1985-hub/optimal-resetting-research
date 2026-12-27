import HorizonTick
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

theorem falling (h:Load L K w₁ U) (hc:CompleteUnit R) (p:0<x) (l:x≤y) :
    0≤(U y).v ∧ (U y).v≤(U x).v := by
  have g:=lt_of_lt_of_le p l
  obtain ⟨μ,ω,v⟩:=((h.actual y g).checked g).1
  refine ⟨v.val.1 0,h.curve.first.decreases hc p l ?_⟩
  intro z a b
  have t:=lt_trans p a
  obtain ⟨μ,ω,m⟩:=((h.actual z t).checked t).1
  have n:0≤ -(U z).d:=m.neg.1 0
  grind

variable [Euclidean R]
include model

theorem timesNine (hc:CompleteUnit R) (hr:0<r) (j:2*(φ₁ r+φ₂ r)=3)
    (p:0<x) (l:x≤y) (q:x≤r) (u:y≤9*x) :
    F 0 y≤2^68*F 0 x := by
  have f:=model.first.nonneg hc hr
  have g:=model.second.nonneg hc hr
  have i:=model.first.elastic hc p q (by grind)
  have k:=model.second.elastic hc p q (by grind)
  obtain ⟨a,e₁,e₂,e₃⟩:=model.belowGates hc p (by grind)
  have z:=lt_of_lt_of_le p l
  have h:=a y z u
  have o:=e₁ y z u
  have d:=e₂ y z u
  have b:=e₃ y z u
  have u₁:=falling model.behind hc p l
  have u₂:=falling model.other hc p l
  have a₁:=YLow.product o.1 u₁.1 o.2 u₁.2
  have a₂:=YLow.product d.1 u₂.1 d.2 u₂.2
  have a₃:=YLow.product b.1 (le_of_lt z) b.2 u
  have a₄:=YLow.product u₁.1 u₂.1 u₁.2 u₂.2
  have a₅:=YLow.product (mul_nonneg b.1 (le_of_lt z)) (mul_nonneg u₁.1 u₂.1) a₃ a₄
  have j₁:=mul_nonneg o.1 u₁.1
  have j₂:=mul_nonneg d.1 u₂.1
  have j₃:=mul_nonneg (mul_nonneg b.1 (le_of_lt z)) (mul_nonneg u₁.1 u₂.1)
  rw [model.meanAt hc z,model.meanAt hc p]
  dsimp only at *
  grind (ematch := 0)
#print axioms timesNine

end Prism.Precision
