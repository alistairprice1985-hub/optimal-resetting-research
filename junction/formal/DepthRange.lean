import DepthGrid
import DepthCrop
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
namespace Depth
variable {qs : List R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {E₀ : R → R}

/-- The whole exact count can be preassigned. One value and interval work for
    every list of distinct rates with this length. An equally spaced list has
    explicit positive barriers. -/
def Available (hc : CompleteUnit R) (b c K L₁ L₂ : R) (m:Nat) :=
  Ready hc b c K L₁ L₂ m ∧
  ∃x y B t : R,0<x ∧ x<y ∧ 0<B ∧ 0<t ∧
    2*t≤((2*m:Nat):R)*(y-x) ∧ 10^44*t*((2*m:Nat):R)^2=1 ∧
    ∀qs:List R,qs.length=m → qs.Nodup → (∀r∈qs,x<r ∧ r<y) →
      Exact hc b c K L₁ L₂ B t x y qs

theorem ample (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (first : 2*b≤L₁) (second : 2*b≤L₂)
    (room : k=0 ∨ 2*b=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤L₁ ∧ (2:R)^k≤L₂)
    (p : 10^160<K*b^2*(1+(k:R))^2) :
    ∃ M:Nat, 1≤M ∧ K*b^2*(1+(k:R))^2≤10^88*(M:R)^4 ∧
      ∀m:Nat,1≤m → m≤M → Available hc b c K L₁ L₂ m := by
  have l : 1≤b⁻¹:=(mul_le_mul_iff_of_pos_left bp).mp (by
    rw [Field.mul_inv_cancel (by grind)];grind)
  have hh (x : R) (p : 2*b≤x) : 2≤b⁻¹*x ∧ x≤b⁻¹*x := by
    constructor
    · apply (mul_le_mul_iff_of_pos_left bp).mp
      rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)];grind
    have :=mul_le_mul_of_nonneg_right l (show 0≤x by grind);grind
  have f:=hh L₁ first
  have s:=hh L₂ second
  have e : k=0 ∨ (2*b=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤b⁻¹*L₁ ∧ (2:R)^k≤b⁻¹*L₂) := by
    rcases room with r | ⟨a,j,v,w⟩
    · exact Or.inl r
    exact Or.inr ⟨a,j,le_trans v f.2,le_trans w s.2⟩
  obtain ⟨M,i,p₀,d⟩:=crop hc exp kp f.1 s.1 e p
  refine ⟨M,i,p₀,?_⟩
  intro m pos bound
  obtain ⟨H,h₁,h₂,h₃,h₄,h₅,h₆⟩:=d m pos bound
  obtain ⟨x,y,B,t,px,order,_,_,pt,pB,price,w,a⟩:=PolynomialArms.selectDeep hc exp kp bp cp
    unit small rfl pos h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨grid hc bp pB pt px rfl pos price w a,x,y,B,t,px,order,pB,pt,w,price,?_⟩
  intro qs l n z
  exact convert hc bp pB pt px (a qs l z) n z
#print axioms ample
end Depth

end Optical.Taper
