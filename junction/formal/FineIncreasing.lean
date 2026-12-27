import BarrierCapHeat
import JunctionLink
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

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Arbor Prism.JunctionLink
variable {u₀ u₁ u₂ : R → R} {L₁ L₂ : R}

theorem fracInc (h : a≤b) (i : a<1) (j : b<1)
    (s : x*(1-a)=a) (t : y*(1-b)=b) : x≤y := by
  have q :=mul_pos (show 0<1-a by grind) (show 0<1-b by grind)
  apply (mul_le_mul_iff_of_pos_right q).mp
  have :=congrArg (fun v => v*(1-b)) s
  have :=congrArg (fun v => v*(1-a)) t
  dsimp only at *
  grind

theorem incMean (hc : CompleteUnit R) (med : Medium u₀ u₁ u₂ b c L₁ L₂ K)
    (obj : ∀ r,0<r → Short.RI.Mean u₀ u₁ u₂ b c L₁ L₂ r (f r))
    (i : 0<x) (j : x≤y) : x*f x≤y*f y := by
  obtain ⟨u,v,w⟩ := med.floor
  obtain ⟨i₀,j₀,r,m,t⟩ := med.lengths
  have a := graph u i₀ j₀ r v w m t
  let U := fun _ : Nat=>f
  have v : Physical c b L₁ L₂ (oriented b c u₀ u₁ u₂) U := fromMean a hc obj
  obtain ⟨p⟩ := a.family hc
  have e (z : R) (d : 0<z) : z*p.moment 0 z<1 ∧ z*f z*(1-z*p.moment 0 z)=z*p.moment 0 z := by
    have q:=p.renewal hc v z d
    change f z*(1-z*p.moment 0 z)=p.moment 0 z at q
    have o:=BarrierCap.hitNN hc m p 0 d
    change 0≤1-z*p.moment 0 z at o
    have g : z*p.moment 0 z≠1:=by
      intro l
      rw [l] at q
      rw [show p.moment 0 z=0 by grind] at l
      grind
    exact ⟨by grind,rfl.trans (by rw [Semiring.mul_assoc,q])⟩
  have h:=e x i
  have g:=e y (lt_of_lt_of_le i j)
  exact fracInc (BarrierCap.increases hc p m i j) h.1 g.1 h.2 g.2
#print axioms incMean
end Fine

end Optical.Taper
