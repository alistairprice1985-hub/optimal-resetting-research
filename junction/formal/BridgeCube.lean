import BridgeKernelStep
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

def cubeTerms (μ : Nat → R) (f : Nat → C R) (u : C R) := terms μ (squareTerms μ f u) u
noncomputable def cubeValue (μ : Nat → R) (f : Nat → C R) := fun z => series (cubeTerms μ f z)
theorem Regular.cubeAbs (p : Regular μ f u) : Absolute (cubeTerms μ f u) := by
  obtain ⟨_,l⟩ := p.gap
  exact divideSummable l p.squareAbs

theorem Regular.sum3 (p : Regular μ f u) : Summed (cubeTerms μ f u) (cubeValue μ f u) :=
  p.cubeAbs.summed p.hc

theorem diffThree (a : C R) (x : R) (p : 0<mag (real x+u)) (q : 0<mag (real x+U)) :
    let h := quot a (real x+u)
    let k := quot a (real x+U)
    let j := quot h (real x+u)
    let l := quot k (real x+U)
    quot l (real x+U) = quot j (real x+u)+(U-u)*(
      quot (real 0-quot j (real x+u)) (real x+U)+
      (quot (quot (real 0-j) (real x+U)) (real x+U)+
      quot (quot (quot (real 0-h) (real x+U)) (real x+U)) (real x+U))) := by
  intro h k j l
  rw [show ∀ v w z : C R, v+(U-u)*(w+z)=v+(U-u)*w+(U-u)*z by
    intro v w z; apply ext <;> simp <;> grind,←diffOne j x p q]
  apply cancel q
  rw [times q,show ∀ v w z : C R, (v+(U-u)*(w+z))*(real x+U)=v*(real x+U)+(U-u)*(w*(real x+U)+z*(real x+U)) by
      intro v w z; apply ext <;> simp <;> grind,times q,times q,times q]
  exact diffTwo a x p q

theorem Regular.threeStep (p : Regular μ f u) :
    StepAt (cubeValue μ f)
      (fun z => value μ (negative (cubeTerms μ f u)) z+
        (squareValue μ (negative (squareTerms μ f u)) z+
        cubeValue μ (negative (terms μ f u)) z)) u := by
  have t := p.next p.abs
  have b := p.next p.squareAbs
  have c := p.next p.cubeAbs
  apply (p.near.and (c.near.and (b.near.and t.near))).imp
  intro z l
  apply l.1.sum3.unique
  apply (p.sum3.add ((l.2.1.sum1.add (l.2.2.1.sum2.add l.2.2.2.sum3)).left (z-u))).eq
  intro i
  exact (diffThree (f i) _ (p.pos i) (l.1.pos i)).symm

theorem uniform3 (hc : CompleteUnit R) (h : ∃ d, Gap μ u d) (b : Absolute g) :
    ∃ B, At u (fun v => mag (cubeValue μ g v)≤B) := by
  obtain ⟨d,k⟩ := h
  obtain ⟨c,l,a⟩ := k.near
  obtain ⟨M,m⟩ := b
  refine ⟨c⁻¹*(c⁻¹*(c⁻¹*M)),a.imp ?_⟩
  intro v s
  have vv (x y : R) (e : c*x≤1*y) : x≤c⁻¹*y := by
    apply (mul_le_mul_iff_of_pos_left l).mp
    rw [←Semiring.mul_assoc,show c*c⁻¹=c⁻¹*c by grind,Field.inv_mul_cancel (by grind)]
    exact e
  have e (w : Nat → C R) (i : Nat) : c*mag (terms μ w v i)≤1*mag (w i) := by
    rw [Semiring.one_mul]; exact divideBound s.1 _ _
  have t (n : Nat) : partialSum (fun i => mag (terms μ g v i)) n≤c⁻¹*M :=
    vv _ _ (summableDom l zero_le_one m (e _) n)
  have h (n : Nat) : partialSum (fun i => mag (squareTerms μ g v i)) n≤c⁻¹*(c⁻¹*M) :=
    vv _ _ (summableDom l zero_le_one t (e _) n)
  exact vv _ _ (seriesBound hc l zero_le_one h (e _))
end Pole
end Bridge
