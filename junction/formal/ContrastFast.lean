import CorrectFastPath
import JunctionLinkArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {P₁ T₁ V₁ W₁ X₁ Y₁:R → Jet R}
variable {N₁ S₁ O₁ H₁:R → R → R} {Q₁:R → Jet R}
variable {κ:Kernel (1:R)} {τ:Kernel c}

theorem fastLast (hc:CompleteUnit R) (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁)
    (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁) : Fast W₁ := by
  have l := p.length
  have bp := p.first
  have cp := p.last
  have i : Inside 1 b := ⟨bp,by grind⟩
  have j : Inside c c := endpoint (le_of_lt cp)
  let a := coeff κ.op (mono 1) b
  let d := coeff τ.op (mono 1) c
  have t := p.full.sin.entire i
  have q := p.suffix.sin.entire j
  obtain ⟨B,_,v,u⟩ := buildProduct hc t q zero_lt_one
    (p.full.sin.represent hc p.full.cos i) (p.suffix.sin.represent hc p.suffix.cos j)
  apply fastScale zero_lt_one v.curve z.factors.w.toCurve
  · intro r hr
    rw [u r hr,(z.identify r hr).2.2.2];grind
  apply fast hc v
  have y : b^5 ≤ 120*a 2 := s2 κ b i
  have x : c^5 ≤ 120*d 2 := s2 τ c j
  have e : 1 ≤ 8*(b^4+c^4) := by
    have m := sq_nonneg (a:=b-c)
    have n := sq_nonneg (a:=b^2-c^2)
    rw [show b=1-c by grind] at m n ⊢
    have := mul_nonneg m (show 0≤(1-c)^2+c^2+1 by
      have := sq_nonneg (a:=1-c);have := sq_nonneg (a:=c);grind)
    have t : 1 ≤ 2*((1-c)^2+c^2) := by grind
    have := YLow.product zero_le_one zero_le_one t t
    grind
  have v₁ : 0 ≤ a 1*d 1 := mul_nonneg (t.nn 1) (q.nn 1)
  have := mul_le_mul_of_nonneg_right e (mul_nonneg bp (le_of_lt cp))
  have := mul_le_mul_of_nonneg_right y (le_of_lt cp)
  have := mul_le_mul_of_nonneg_right x bp
  have := mul_nonneg bp (le_of_lt cp)
  change 1*con a d 0 ≤ 2000*(1*con a d 2)
  have e₀ : a 0=b := sinInit _ _
  have e₁ : d 0=c := sinInit _ _
  simp only [con,shift,e₀,e₁]
  grind
end Contrast
