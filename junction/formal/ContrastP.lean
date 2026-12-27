import ContrastSecant
import CorrectFastPath
import ClearJet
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

theorem pathPeak (hc:CompleteUnit R) (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁)
    (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁) (l:0≤r) :
    1≤360*(P₁ r).dd := by
  have a := endpoint (zero_le_one (R:=R))
  have u := p.full.cos.entire a
  obtain ⟨X,w⟩ := u.offset.realize hc
  have v : ∀ r,0≤r → (P₁ r).v=(X r).v := by
    intro x h
    apply ArmAbs.extendEq z.mean.diff w.curve.diff _ h
    intro t j
    have q := le_of_lt j
    have s := transferOffset u (p.full.cos.represent hc p.full.cos a) w.val q
    rw [cosInit] at s
    have := (z.identify t q).1
    apply Tower.inject j;grind
  have y := Clear.agreeD z.mean.diff w.curve.diff v
  rw [Clear.agreeD z.mean.twice w.curve.twice y r l]
  have g := w.second.low l
  simp only [delta,Semiring.natCast_succ,Semiring.natCast_zero,shift] at g
  have t : 1≤720*coeff κ.op (mono 0) 1 3 := by
    have := c3 κ 1 a
    change (1:R)^6 ≤ 720*iter κ.op (mono 0) 3 1 at this
    rw [Semiring.one_pow] at this
    exact this
  grind

theorem secBound (hc:CompleteUnit R) (p:Curve M₀)
    (n:∀t,0≤t → 0≤(M₀ t).dd)
    (v:0≤(M₀ r).v) (h:0≤(M₀ r).d) (l:0≤r)
    (s:8*r≤1) (q:4*t=1) : (M₀ r).v≤(M₀ t).v ∧ (M₀ r).d≤8*(M₀ t).v := by
  have a := Reflect.weak hc (p.diff.sub (D.id.mul (D.const (M₀ r).d))) l
    (show r≤t by grind) (by
      intro z i _
      have := Reflect.weak hc p.twice l (le_of_lt i) (fun w j _=>n _ (by grind))
      grind)
  have := mul_le_mul_of_nonneg_right (show 1≤8*(t-r) by grind) h
  have := congrArg (fun t=>t*(M₀ r).d) q
  grind

theorem initial (hc:CompleteUnit R) (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁)
    (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁) (l:0≤r) : 1≤(T₁ r).v ∧ c≤(V₁ r).v := by
  have a : Inside 1 b := ⟨p.first,by have := p.last;have := p.length;grind⟩
  have j := ((p.full.sin.represent hc p.full.cos (endpoint zero_le_one)).zero (p.full.sin.entire (endpoint zero_le_one)))
  have k := ((p.full.cos.represent hc p.full.cos a).zero (p.full.cos.entire a))
  have b := endpoint (le_of_lt p.last)
  have e := (p.suffix.sin.represent hc p.suffix.cos b).zero (p.suffix.sin.entire b)
  rw [sinInit] at j e
  rw [cosInit] at k
  have v := (z.identify 0 (le_refl _)).2
  have := floorPath hc z.factors.s l
  have := floorPath hc z.factors.v l
  grind
end Contrast
