import ContrastTail
import CorrectFast
import Low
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
variable {d₀:Short.RI.Segment w₁ L K} (o:Short.RI.Solver d₀)

theorem large (a:0≤r) (b:10000000000*r≤1) (l:30000≤L) : 10000≤o.model.rho r := by
  apply Classical.byContradiction
  intro h
  have u := mul_le_mul_of_nonneg_left (show o.model.rho r≤10000 by grind) a
  have z := mul_nonneg a (le_of_lt (o.rhoPositive a))
  have hc := d₀.complete
  have i : Inside L 30000 := ⟨by grind,l⟩
  have v : (2:R)*(-(d₀.tail (o.f r)).val 0)+30000≤
      2*(-(d₀.tail (o.f r)).val 30000) := by
    have t := rise hc (((d₀.tailD (o.f r)).scale hc (-2)).minus (Pr.ident hc) hc)
      (le_refl _) i.1 l (by
        intro x p q
        have k : Inside L x := ⟨p,le_trans q l⟩
        have := (squeezeF o a k).1
        have := mul_le_mul_of_nonneg_right q z
        have := mul_le_mul_of_nonneg_right (d₀.speed.floor x k) (o.nn a k)
        grind)
    grind
  rw [leftTail o a] at v
  have := o.tail_nn a i
  grind

structure ArmData (L K:R) (w₁:R → R) (X:R → Jet R) : Prop extends EndData L w₁ X where
  gain : ∀r,0≤r → 0≤(X r).v+r*(X r).d
  low : K≤2 → ∀r,0≤r → YLow.Arm 128 r (X r)
  big : ∀r,0≤r → 10000000000*r≤1 → 30000≤L → 10000≤(X r).v

theorem loaded (hc:CompleteUnit R) (l:0≤L) (q:Density L w₁)
    (u:∀ x,Inside L x → w₁ x≤K) : ∃ X,ArmData L K w₁ X := by
  by_cases e:L=0
  · subst L
    refine ⟨fun _ => High.zeroJ R,⟨⟨⟨D.const 0,D.const 0⟩,fun _ _ => le_refl _,
      fun x => pointLeaf hc w₁ 0 1 x,?_,?_⟩,?_,?_,?_⟩⟩
    · intro r _ x
      rw [show r*(High.zeroJ R).v*x=0 by unfold High.zeroJ; dsimp; grind]
      exact pointLeaf hc _ _ _ _
    · rintro r _ y ⟨_,_,_,_,a,b⟩; grind
    · intro r _;simp [High.zeroJ];grind
    · intro _ r _;refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> simp only [High.zeroJ] <;> grind
    intro r _ _ h;grind
  have p : Short.RI.Segment w₁ L K := ⟨hc,by grind,q,u⟩
  obtain ⟨d⟩ := solverExists p
  refine ⟨d.model.X,⟨⟨d.model.smooth,fun _ h => (d.model.response.tail _ h).nn,
    ?_,fun _ h x => d.leaf h x,fun _ h _ z => Solver.noFlux p h z⟩,
    fun _ a=>Correct.rateGain d a,?_,fun _ a h l=>large d a h l⟩⟩
  · intro x
    have j : (d.model.X 0).v=p.mass := d.atZero
    rw [j]; exact leafZero _ _
  intro b r a
  refine ⟨d.model.response.tail _ a,?_,Correct.rateGain d a⟩
  change (d.model.rho r)^3≤3*128*(- -d.model.loss r)
  have := cube d a
  have z : 0≤d.model.loss r := d.model.b.nonneg (d.model.f r)
  have := mul_le_mul_of_nonneg_right b z
  grind
end Contrast
