import ContrastFast
import ContrastLong
import ContrastGap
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

theorem anchor (hc:CompleteUnit R) (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁)
    (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁)
    (m:ArmData x K w₁ X₁) (n:ArmData y K w₂ Y₁)
    (a:384≤r) : 0<(profile P₁ T₁ V₁ W₁ X₁ Y₁ r).d := by
  obtain ⟨i,j⟩ := fastBoth hc p z
  have k := fastLast hc p z
  have d : 0<r := by grind
  have e := le_of_lt d
  have g := m.nn r e
  have h := n.nn r e
  have t := m.gain r e
  have q := n.gain r e
  have b := mul_le_mul_of_nonneg_right (i _ a) g
  have c := mul_le_mul_of_nonneg_right (j _ a) h
  have f := mul_le_mul_of_nonneg_right (k _ a) (mul_nonneg e (mul_nonneg g h))
  have := mul_nonneg (z.factors.s.signs r e).1 t
  have := mul_nonneg (z.factors.v.signs r e).1 q
  have := mul_nonneg (mul_nonneg (z.factors.w.signs r e).1 t) (mul_nonneg e h)
  have := mul_nonneg (mul_nonneg (z.factors.w.signs r e).1 q) (mul_nonneg e g)
  have pp := lt_of_le_of_lt (z.mean.pos 0 (le_refl _)).1
    (z.mean.twice.strict hc (le_refl _) d (fun _ l _ => (z.mean.pos _ (le_of_lt l)).2))
  have := mul_pos d pp
  apply (mul_lt_mul_iff_of_pos_left d).mp
  simp only [profile,YLow.mean,YLow.interval,junction,YLow.rate,YLow.add,times]
  grind

theorem Ident.jet (p:Ident m f) (v:Curve M₀) (q:∀x,0<x → val M₀ x=f x) (l:0≤r) :
    m 0 r=(M₀ r).v ∧ m 1 r=(M₀ r).d ∧ m 2 r=(M₀ r).dd := by
  have a := fun x (j:0≤x)=>ArmAbs.extendEq (p.1 0) v.diff
    (fun t h=>(p.2 t h).trans (q t h).symm) j
  have b := Clear.agreeD (p.1 0) v.diff a
  exact ⟨a r l,b r l,Clear.agreeD (p.1 1) v.twice b r l⟩

variable {g₀:Arbor.Medium w₀ w₁ w₂ b c x y K}
theorem matchJet (hc:CompleteUnit R) (o:Ident m (g₀.meanTable hc 0))
    (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁) (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁)
    (i:ArmData x K w₁ X₁) (j:ArmData y K w₂ Y₁)
    (v:κ=RI.kernel hc g₀.floor.1)
    (t:τ=RI.kernel hc (regSuffix g₀.floor.1 g₀.lengths.1 g₀.lengths.2.2.1))
    (l:0≤r) : m 1 r=(profile P₁ T₁ V₁ W₁ X₁ Y₁ r).d ∧
      m 2 r=(profile P₁ T₁ V₁ W₁ X₁ Y₁ r).dd := by
  subst κ τ
  have h := z.factors
  have cv := z.mean.toCurve.mean h.s.toCurve h.v.toCurve h.w.toCurve i.curve j.curve
  apply And.right (o.jet cv _ l)
  intro t s
  have d := le_of_lt s
  have u := Prism.JunctionLink.solution i.toEndData j.toEndData hc p.first p.last p.length p z d
  have a := canonical hc g₀
  exact ((a.spatial _ d _).mp u).trans (a.positive t s)

theorem upperRate (hc:CompleteUnit R) : UpperRate hc := by
  intro b c x y K w₀ w₁ w₂ g m a r l d
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g.lengths
  obtain ⟨s,h₁,h₂⟩ := g.floor
  obtain ⟨X,i⟩ := loaded hc l₁ h₁ g.ceiling.2.1
  obtain ⟨Y,j⟩ := loaded hc l₂ h₂ g.ceiling.2.2
  obtain ⟨C,S,A,B,P,T,V,W,p,z⟩ := regPath hc s hb hl unit
  have q := (matchJet hc a p z i j rfl rfl l).1
  by_cases v:384≤r
  · have := anchor hc p z i j v
    grind
  grind
end Contrast
