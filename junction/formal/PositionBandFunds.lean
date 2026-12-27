import RippleLarge
import PositionInstall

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

/-- The nominal grid uses a fraction c/2 of one core in scaled
    coordinates. Shrinking this fraction costs only the factor c². -/
theorem funds {N : Nat} (hc : CompleteUnit R) (cp : 0<c) (tp : 2≤T)
    (fund : 10^6*(2:R)^N≤T*c^2) (pj : 65536≤j) (cut : 10*j≤N)
    (_ep : 0<ε) (tiny : ε*(2:R)^j≤1) :
    ∃ d M u α D₀ n k, 2*d=c ∧ ε≤α ∧ 1≤k ∧ (N+1)*(j+1)≤8388608*k ∧
      Plan M u T d α D₀ n k := by
  obtain ⟨d,dp,path⟩ := splitTol cp (show (0:R)<2 by grind)
  have bill : (2:R)^(3*j+8*(N/32+1))≤T*d^2 := by
    have cost := Ripple.base (R:=R) N
    have bound := High.pow_mono (a:=(2:R)) (by grind)
      (show 3*j+8*(N/32+1)≤N by omega)
    rw [←path] at fund
    grind
  have g := divideBudget (n:=j) (j:=N/32+1) (B:=T) (b:=d) bill
  let α := ((2:R)^j)⁻¹
  have ap : 0<α := inv_pos_iff.mpr (power_pos (by grind) _)
  have inv : α*2^j=1 := Field.inv_mul_cancel (by have := Ripple.base (R:=R) j;grind)
  have af : ε≤α := by
    have := mul_le_mul_of_nonneg_left tiny (le_of_lt ap)
    have := congrArg (fun z => ε*z) inv
    grind
  obtain ⟨l,v,st⟩ := allocate pj
  have bu := mul_le_mul_of_nonneg_left (High.pow_mono (a:=(2:R)) (by grind) v) (le_of_lt ap)
  obtain ⟨u,D,pl⟩ := fit hc l (N/32+1) dp tp ap (by rw [inv] at bu;exact bu) g
  refine ⟨_,_,_,_,_,_,_,path,af,?_,?_,pl⟩
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have r := Nat.mul_le_mul (show N+1≤32*(N/32+1) by omega) st
  have z : 32*(N/32+1)*(131072*2^l)=4194304*(2^l*(N/32+1)) := by grind
  omega

#print axioms funds

end PositionBand
