import PrismCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

structure Load (L K : R) (ρ : R → R) (U : R → Jet R) : Prop where
  curve : JetCurve U
  actual : ∀ r,0<r → Reflector ρ L K r (U r)
  force : ∀ r x y,0<r → Leaf ρ L r 0 x y → y=r*(U r).v*x

theorem loads (hc : CompleteUnit R) (l : 0≤L) (p : Density L ρ)
    (q : ∀ x, Inside L x → ρ x≤K) : ∃ U, Load L K ρ U := by
  by_cases g : L=0
  · subst L
    refine ⟨fun _ => High.zeroJ R,⟨Moments.Der.const 0,Moments.Der.const 0⟩,fun _ _ => Or.inl ⟨rfl,rfl⟩,?_⟩
    intro r x y _ h
    obtain ⟨_,_,_,_,b,c⟩ := h
    simp only [High.zeroJ]; grind
  have k : Short.RI.Segment ρ L K := ⟨hc,by grind,p,q⟩
  obtain ⟨d⟩ := solverExists k
  exact ⟨d.model.X,curve d.model.smooth,fun _ _ => Or.inr ⟨k,d,rfl⟩,
    fun _ _ _ e h => d.force (le_of_lt e) h⟩

end Prism
