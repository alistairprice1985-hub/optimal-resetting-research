import PrismReference
import PrismCount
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

open Bridge DiskProof
variable {τ : Nat → R}

/-- No spectral hypothesis is made on the through path. -/
def Arms [Euclidean R] (w₁ w₂ : R → R) (d e r K Z A D : R)
    (U V : R → Jet R) (m : Table R) (n : Nat) :=
  ∃ x y, Modal K r n U x ∧ Modal K r n V y ∧
    ((∀ q : Model R,q.x=x → q.y=y → Blocks q A D) ∨
      Detection w₁ w₂ d e K Z A D m n)

theorem upper (hc : CompleteUnit R) (ha : 12800≤A) (hd : 1≤D)
    (g : Medium w₀ w₁ w₂ b c d e K)
    (roots : Moments.Roots (Moments.Stationary (g.meanTable hc)) n t τ)
    (input : ∀ [Euclidean R], ∀ T T₁ T₂ φ φ₁ φ₂ U V P,
      Physical w₀ w₁ w₂ b c d e K (g.meanTable hc) T T₁ T₂ φ φ₁ φ₂ U V P →
      ∀ r Z,0<r → 1≤K*r → r≤288 → 2*(φ₁ r+φ₂ r)=3 → Z^2=K*r → 1≤Z →
        Arms w₁ w₂ d e r K Z A D U V (g.meanTable hc) n) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  obtain ⟨T,T₁,T₂,φ,φ₁,φ₂,U,V,P,h⟩ := build hc (g.solved hc)
  have k := g.bound
  apply certified hc k ha hd h roots
  intro _ r Z p l u eq z w
  obtain ⟨x,y,i,j,b⟩ := input _ _ _ _ _ _ _ _ _ h r Z p l u eq z w
  obtain ⟨q,v,t,s,y,e⟩ := road h hc (by grind) p eq i j
  refine ⟨q,by rw [z]; exact s,by rw [z]; exact y,e,?_⟩
  rcases b with a|a
  · exact Or.inl (a q v t)
  exact Or.inr a

theorem cutoff (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K) :
    ∃ r,0<r ∧ 1≤K*r ∧ r≤288 ∧ ∀ s,r≤s →
      0<g.meanTable hc 0 s ∧ g.meanTable hc 0 s≤2*s*(-g.meanTable hc 1 s) ∧
      0< -g.meanTable hc 1 s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := build hc (g.solved hc)
  obtain ⟨r,p,l,u,_,v⟩ := h.high hc g.bound
  exact ⟨r,p,l,u,v⟩

#print axioms upper
#print axioms cutoff

end Prism
