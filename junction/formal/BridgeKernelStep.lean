import BridgeKernel
import BridgeAnalytic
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

theorem Regular.oneStep (p : Regular μ f u) :
    StepAt (value μ f) (value μ (negative (terms μ f u))) u := by
  have t := p.next p.abs
  apply (p.near.and t.near).imp
  intro z l
  apply l.1.sum1.unique
  apply (p.sum1.add (l.2.sum1.left (z-u))).eq
  intro i
  exact (diffOne (f i) _ (p.pos i) (l.1.pos i)).symm

theorem Regular.twoStep (p : Regular μ f u) :
    StepAt (squareValue μ f)
      (fun z => value μ (negative (squareTerms μ f u)) z+
        squareValue μ (negative (terms μ f u)) z) u := by
  have t := p.next p.abs
  have b := p.next p.squareAbs
  apply (p.near.and (b.near.and t.near)).imp
  intro z l
  apply l.1.sum2.unique
  apply (p.sum2.add ((l.2.1.sum1.add l.2.2.sum2).left (z-u))).eq
  intro i
  exact (diffTwo (f i) _ (p.pos i) (l.1.pos i)).symm

theorem absNeg (h : Absolute f) : Absolute (negative f) :=
  h.compare zero_lt_one zero_le_one (by intro i; unfold negative; rw [magNeg]; exact le_refl _)

theorem uniformBound (hc : CompleteUnit R) (h : ∃ d, Gap μ u d) (b : Absolute g) :
    ∃ A B, At u (fun v => mag (value μ g v)≤A ∧ mag (squareValue μ g v)≤B) := by
  obtain ⟨d,k⟩ := h
  obtain ⟨c,l,a⟩ := k.near
  obtain ⟨M,m⟩ := b
  refine ⟨c⁻¹*M,c⁻¹*(c⁻¹*M),a.imp ?_⟩
  intro v s
  have r : ∀ i, c*mag (terms μ g v i)≤1*mag (g i) := by
    intro i
    rw [Semiring.one_mul]
    exact divideBound s.1 _ _
  have vv (x y : R) (e : c*x≤1*y) : x≤c⁻¹*y := by
    apply (mul_le_mul_iff_of_pos_left l).mp
    rw [←Semiring.mul_assoc,show c*c⁻¹=c⁻¹*c by grind,Field.inv_mul_cancel (by grind)]
    exact e
  have t (n : Nat) : partialSum (fun i => mag (terms μ g v i)) n≤c⁻¹*M :=
    vv _ _ (summableDom l zero_le_one m r n)
  refine ⟨vv _ _ (seriesBound hc l zero_le_one m r),?_⟩
  apply vv _ _
  apply seriesBound hc l zero_le_one t
  intro i
  rw [Semiring.one_mul]
  exact divideBound s.1 _ _


theorem Regular.smooth1 (p : Regular μ f u) : Smooth0 (value μ f) u := by
  obtain ⟨_,_,a⟩ := uniformBound p.hc p.gap (absNeg p.abs)
  exact smoothStep p.oneStep (a.imp (fun _ v => v.1))

theorem Regular.smooth2 (p : Regular μ f u) : Smooth0 (squareValue μ f) u := by
  obtain ⟨_,B,a⟩ := uniformBound p.hc p.gap (absNeg p.abs)
  obtain ⟨A,_,b⟩ := uniformBound p.hc p.gap (absNeg p.squareAbs)
  apply smoothStep (A:=A+B) p.twoStep
  apply (a.and b).imp
  intro v t
  have := t.1.2
  have := t.2.1
  exact le_trans (magAdd _ _) (by grind)

theorem Regular.germs (p : Regular μ f u) (n : Nat) :
    Germ n (value μ f) u ∧ Germ n (squareValue μ f) u := by
  induction n generalizing f with
  | zero =>
    exact ⟨p.near.imp (fun _ l => l.smooth1),p.near.imp (fun _ l => l.smooth2)⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (p.next p.abs)
    have j := (ih (p.next p.squareAbs)).1
    exact ⟨⟨_,p.oneStep,a⟩,⟨_,p.twoStep,j.add b⟩⟩

theorem Regular.analytic (p : Regular μ f u) (n : Nat) :
    Analytic n (value μ f) (fun z => real 0-squareValue μ f z) u := by
  obtain ⟨a,b⟩ := p.germs n
  have t := p.next p.abs
  refine ⟨⟨_,p.oneStep,(t.germs 3).1,?_⟩,(Germ.const _).sub b,a⟩
  rw [show real 0-squareValue μ f u=real (-1)*squareValue μ f u by
    apply ext <;> simp <;> grind]
  apply t.sum1.unique
  apply (p.sum2.left (real (-1))).eq
  intro i
  change real (-1)*quot (terms μ f u i) (real (μ i)+u)=
    quot (real 0-terms μ f u i) (real (μ i)+u)
  rw [neg (p.pos i)]
  apply ext <;> simp <;> grind
#print axioms Regular.analytic
end Pole

end Bridge
