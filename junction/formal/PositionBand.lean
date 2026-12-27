import PositionBandTune
import PositionBandFunds
import Ripple
import JunctionLinkZero

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper Ripple Switch.BM
namespace PositionBand
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J E : R → R}
variable {Z : Nat → R} {θ φ : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}
variable {ξ ζ η κ a₁ a₂ B₁ B₂ τ : R}
variable {D₀ : Nat → R} {v₀ v₁ v₂ : Nat → R → R}

open Arbor Prism.JunctionLink

/-- Identify the two-profile readout with the canonical mean. -/
theorem canonicalList {w' : R → R} (g : Medium (fun _ => 1) w w' b c X Y K)
    (a : Result g hc f) (s : Selected k q f) : Selected k q (physicalMean g hc) := by
  have j := canonical hc g
  have u (r) (l : 0≤r) : f r=physicalMean g hc r :=
    (j.spatial _ l _).mp ((a.spatial _ l _).mpr rfl)
  obtain ⟨v,t,h⟩ := s
  refine ⟨v,?_,?_⟩
  · intro i l
    have x := t i l
    refine ⟨x.1,?_⟩
    intro y r
    rw [←u _ x.1,←u _ r]
    exact x.2 y r
  intro i j x y
  obtain ⟨m,z,p,r,q⟩ := h i j x y
  have l := (t i (by omega)).1
  exact ⟨m,z,p,r,by rw [←u _ l,←u _ (le_trans l (le_of_lt p))];exact q⟩

/-- A fixed junction and two individually prescribed lengths. In the
coarser range, the count grows as a product of two dyadic indices.
Each density belongs to the design class chosen before the tuning. -/
theorem full {N : Nat} (design : Boundary.Design R) (hc : CompleteUnit R)
    (bp : 0<b) (cp : 0<c) (unit : b+c=1) (kp : 1≤K)
    (la : 0<a₁) (lb : 0<a₂) (ua : 4*a₁≤b) (ub : 4*a₂≤b)
    (fa : 4*a₁≤X) (fb : 4*a₂≤Y) (tp : 2≤T)
    (left : 10^6*T≤K*a₁^2) (right : 10^6*T≤K*a₂^2)
    (cost : 10^6*T*b≤K*a₁*a₂^2 ∨ 10^6*T*b≤K*a₂*a₁^2)
    (fund : 10^6*(2:R)^N≤T*c^2) (pj : 65536≤j) (cut : 10*j≤N)
    (ep : 0<ε) (tiny : ε*(2:R)^j≤1) :
    ∃ (k : Nat) (w v : R → R), 1≤k ∧ (N+1)*(j+1)≤8388608*k ∧
      design.accepts w ∧ design.accepts v ∧
      ∃ g : Medium (fun _ => 1) w v b c X Y K, Selected k (1+ε) (physicalMean g hc) := by
  obtain ⟨d,M,u,α,D₀,n,k,d₀,ae,kl,len,p⟩ := funds hc cp tp fund pj cut ep tiny
  have bu : b≤1 := by grind
  have du : 2*d≤1 := by grind
  obtain ⟨B₁,h₁⟩ := makeArm la fa ua bu du tp left
  obtain ⟨B₂,h₂⟩ := makeArm lb fb ub bu du tp right
  have cfg : Pairing a₁ a₂ B₁ B₂ X Y K b c d T := ⟨h₁,h₂,d₀,cost⟩
  obtain ⟨w,v,F,i,x,⟨g,g₀⟩,y⟩ := tune design hc p cfg bp cp unit kp
  exact ⟨k,w,v,kl,len,i,x,g,canonicalList g g₀ (weaken ep (by grind) y.selected)⟩

#print axioms full

end PositionBand
