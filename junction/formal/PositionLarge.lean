import PositionMargin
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

/-- Two nested stacks of distinct base densities allow a common
list of equal-level minima with every required barrier, including
when either arm is very short. -/
theorem large (design : Boundary.Design R) (hc : CompleteUnit R)
    (q₂ : 2≤q) (pos : 1≤k) (cost : (4096000*q)^(2*k)≤T) :
    ∃ w v F, design.accepts w ∧ design.accepts v ∧
      Physical hc b c L₁ L₂ K w v F ∧ Ridge k q F := by
  have unit:=p.unit
  have bc:2*(b*c)≤1 := by
    have h : (b+c)^2 = 1 := by rw [unit]; grind
    have j : 0 ≤ b^2 :=sq_nonneg
    have i : 0 ≤ c^2 :=sq_nonneg
    have ident : (b+c)^2 = b^2 + c^2 + 2*(b*c) := by grind
    have th : b^2 + c^2 + 2*(b*c) = 1 := ident.symm.trans h
    grind -ring
  have q₀:2≤1000*q:=by grind
  have b₁:2*a₁≤1:=by have :=p.tiny;grind
  have b₂:2*a₂≤1:=by have :=p.slim;grind
  have rule:4096*(1000*q)=4096000*q:=by grind
  obtain ⟨Z,s⟩:=scales pos p.left b₁ p.bp₁ q₀ (by rw [rule,p.link₁];exact cost)
  obtain ⟨Z',u⟩:=scales pos p.right b₂ p.bp₂ q₀ (by rw [rule,p.link₂];exact cost)
  obtain ⟨_,_,_,_,_,_,_,_,d⟩:=Position.route hc p.bp p.cp p.unit
  obtain ⟨δ,j,t⟩:=splitTol (lt_of_lt_of_le p.positive p.wide) (show 0<100*q by grind)
  have a:Ripple.Bands Z B₁ k:=⟨s.kp,s.pos,s.drop,fun h =>s.under h⟩
  have l : 0<L₁ := by have :=p.left;have :=p.less;grind
  have r : 0<L₂ := by have :=p.right;have :=p.more;grind
  refine Position.install (T:=2*δ) design d l r (le_trans p.bp₁ p.cap₁) j a
    (fun _ h => layerSegment s hc l p.cap₁ h) (fun _ h =>layerSegment u hc r p.cap₂ h)
    (layerLip s p.cap₁) (layerLip u p.cap₂) ?_
  exact fun _ h _ w₀ => p.margin s u d q₂ (by grind) j t h w₀

end Plan
#print axioms Plan.large

end Position
