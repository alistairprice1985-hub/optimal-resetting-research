import ContrastP
import ContrastMajor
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

theorem capsPath (hc:CompleteUnit R) (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁)
    (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁) (u:∀ x,Inside 1 x → κ.w x≤2)
    (h:4*t=1) : (P₁ t).v≤4 ∧ (T₁ t).v≤2 ∧ (V₁ t).v≤4*c ∧ (W₁ t).v≤4*c := by
  have rt : 0≤t := by grind
  have b₀ := p.first
  have c₀ := p.last
  have := p.length
  have j : Inside 1 b := ⟨b₀,by grind⟩
  have k := endpoint (le_of_lt c₀)
  have v (x) (l:Inside c x) : τ.w x≤2 := by
    rw [p.same x l]
    apply u;unfold Inside at *;grind
  have a := cosMajor hc u p.full (endpoint zero_le_one) (le_refl _) rt (by grind)
  have i := cosMajor hc u p.full j j.2 rt (by grind)
  have e := cosMajor hc v p.suffix k (by grind) rt (by grind)
  have g := p.full.cos.sign t rt b j
  have m := p.full.sin.sign t rt b j
  have n := p.suffix.sin.sign t rt c k
  have := YLow.product g n i.1 e.2
  have := YLow.product m n (show S₁ t b≤2 by grind) e.2
  have := z.identify t rt
  have := congrArg (fun r=>r*(P₁ t).v) h
  grind

theorem pathLow (hc:CompleteUnit R) (p:Vol.Path b c κ τ N₁ S₁ O₁ H₁)
    (z:Matches b c N₁ S₁ H₁ P₁ T₁ V₁ W₁) (u:∀ x,Inside 1 x → κ.w x≤2)
    (l:0≤r) (s:8*r≤1) : YLow.Path 128 c (P₁ r) (T₁ r) (V₁ r) (W₁ r) := by
  let t := (4:R)⁻¹
  have h : 4*t=1 := Field.mul_inv_cancel (by grind)
  obtain ⟨a,b₀,v,w⟩ := capsPath hc p z u h
  have g := z.mean.pos r l
  have d := z.mean.growing r l
  have e := secBound hc z.mean.toCurve (fun x i=>le_of_lt (z.mean.pos x i).2)
    (show 0≤(P₁ r).v by grind) g.1 l s h
  have tb {M₀:R → Jet R} (q:PathFactor M₀) := secBound hc q.toCurve (fun x i=>(q.signs x i).2.2)
    (q.signs r l).1 (q.signs r l).2.1 l s h
  have := tb z.factors.s;have := tb z.factors.v;have := tb z.factors.w
  have := z.factors.s.signs r l;have := z.factors.v.signs r l;have := z.factors.w.signs r l
  have := p.last
  have := initial hc p z l
  have := pathPeak hc p z l
  constructor <;> grind
end Contrast
