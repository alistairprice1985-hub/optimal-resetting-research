import BridgeFractions
import BridgePoleGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

namespace Pole
variable {μ : Nat → R}
def terms (μ : Nat → R) (f : Nat → C R) (u : C R) := fun i => quot (f i) (real (μ i)+u)
def squareTerms (μ : Nat → R) (f : Nat → C R) (u : C R) := terms μ (terms μ f u) u
def negative (f : Nat → C R) := fun i => real 0-f i
noncomputable def value (μ : Nat → R) (f : Nat → C R) := fun z => series (terms μ f z)
noncomputable def squareValue (μ : Nat → R) (f : Nat → C R) := fun z => series (squareTerms μ f z)

structure Regular (μ : Nat → R) (f : Nat → C R) (u : C R) : Prop where
  hc : CompleteUnit R
  gap : ∃ d, Gap μ u d
  abs : Absolute (terms μ f u)

theorem divideBound (p : Gap μ u d) (f : Nat → C R) (i : Nat) :
    d*mag (terms μ f u i) ≤ mag (f i) := by
  have e := mul_le_mul_of_nonneg_left (p.2 i) (magNN (terms μ f u i))
  have j : mag (terms μ f u i)*mag (real (μ i)+u)=mag (f i) := magQuot (p.pos i) _
  grind

theorem divideSummable (p : Gap μ u d) (k : Absolute f) : Absolute (terms μ f u) :=
  k.compare p.1 zero_le_one (by intro i; rw [Semiring.one_mul]; exact divideBound p f i)

theorem Regular.pos (p : Regular μ f u) (i : Nat) : 0<mag (real (μ i)+u) := by
  obtain ⟨_,l⟩ := p.gap
  exact l.pos i

theorem Regular.transfer (p : Regular μ f u) (g : Gap μ q d) : Regular μ f q := by
  have l := g.1
  have b := magNN (q-u)
  refine ⟨p.hc,⟨_,g⟩,p.abs.compare l (by grind : 0≤d+mag (q-u)) ?_⟩
  intro i
  let A := mag (terms μ f u i)
  let B := mag (terms μ f q i)
  let T := mag (real (μ i)+q)
  have a : A*mag (real (μ i)+u)=mag (f i) := magQuot (p.pos i) _
  have v : B*T=mag (f i) := magQuot (g.pos i) _
  have e : A*mag (real (μ i)+u)≤A*(T+mag (q-u)) :=
    mul_le_mul_of_nonneg_left (distChange (μ i) u q) (magNN _)
  have m : d≤T := g.2 i
  change d*B≤(d+mag (q-u))*A
  by_cases k : B≤A
  · have := mul_le_mul_of_nonneg_left k (le_of_lt l)
    have := mul_nonneg b (show 0≤A from magNN _)
    grind
  have := mul_le_mul_of_nonneg_right m (show 0≤B-A by grind)
  grind

theorem Regular.near (p : Regular μ f u) : At u (Regular μ f) := by
  obtain ⟨_,l⟩ := p.gap
  obtain ⟨_,_,k⟩ := l.near
  exact k.imp (fun _ v => p.transfer v.1)

theorem Regular.squareAbs (p : Regular μ f u) : Absolute (squareTerms μ f u) := by
  obtain ⟨_,l⟩ := p.gap
  exact divideSummable l p.abs

theorem Regular.next (p : Regular μ f u) (k : Absolute g) : Regular μ (negative g) u := by
  obtain ⟨_,l⟩ := p.gap
  refine ⟨p.hc,p.gap,divideSummable l (k.compare zero_lt_one zero_le_one ?_)⟩
  intro i
  unfold negative
  rw [magNeg]
  exact le_refl _

theorem Regular.sum1 (p : Regular μ f u) : Summed (terms μ f u) (value μ f u) :=
  p.abs.summed p.hc

theorem Regular.sum2 (p : Regular μ f u) : Summed (squareTerms μ f u) (squareValue μ f u) :=
  p.squareAbs.summed p.hc
#print axioms Regular.transfer
end Pole

end Bridge
