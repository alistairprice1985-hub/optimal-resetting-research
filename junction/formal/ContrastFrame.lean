import ContrastIntegral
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
variable {V₁ S₁:R → R → R} {u v:R → R}

theorem current (l:0≤L) (d:Density L w₀)
    (h:Edge w₀ L r 0 f g) (hc:CompleteUnit R) :
    g L=g 0+r*flow (RI.kernel hc d) f := by
  obtain ⟨u,a,b⟩ := h.second
  have q : Reg L (wt w₀ f) := d.variation.mul (h.first.reg hc)
  have j := a.ok.equalI (q.scale r) hc (endpoint l) (by
    intro x z;rw [b x z];unfold wt;grind)
  rw [a.eqn _ (endpoint l),j,q.scaleI hc r (endpoint l)]
  rfl

theorem identifyArm (hc:CompleteUnit R) (l:0≤L) (d:Density L w₀)
    (p:Pair (RI.kernel hc d) V₁ S₁) (a:EndData L w₀ M₀) (z:0<r) :
    flow (RI.kernel hc d) (V₁ r)=(M₀ r).v*(1+r*flow (RI.kernel hc d) (S₁ r)) := by
  obtain ⟨u,v,j,k,c,s,i,t⟩ := RI.frame l p (le_of_lt z)
  obtain ⟨f,g,b,x,y,w⟩ := a.leaf _ (le_of_lt z) 1
  have h := j.add k (-(r*(M₀ r).v))
  have q := (b.sub h).vanish d (le_of_lt z)
    (by simp only [RI.diff];rw [x,c,s];grind) (by simp only [RI.diff];rw [i,t];grind) (endpoint l)
  have m := q.2
  simp only [RI.diff] at m
  rw [w,current l d j hc,current l d k hc,i,t] at m
  apply le_antisymm
  all_goals apply (mul_le_mul_iff_of_pos_left z).mp;grind
end Contrast
