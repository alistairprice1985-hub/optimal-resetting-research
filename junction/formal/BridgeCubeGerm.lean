import BridgeCube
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
theorem Regular.smooth3 (p : Regular μ f u) : Smooth0 (cubeValue μ f) u := by
  obtain ⟨_,B,a⟩ := uniformBound p.hc p.gap (absNeg p.squareAbs)
  obtain ⟨A,_,b⟩ := uniformBound p.hc p.gap (absNeg p.cubeAbs)
  obtain ⟨D,d⟩ := uniform3 p.hc p.gap (absNeg p.abs)
  apply smoothStep (A:=A+(B+D)) p.threeStep
  apply (a.and (b.and d)).imp
  intro v t
  have := magAdd (squareValue μ (negative (squareTerms μ f u)) v) (cubeValue μ (negative (terms μ f u)) v)
  exact le_trans (magAdd _ _) (by have := t.1.2; have := t.2.1.1; have := t.2.2; grind)

theorem Regular.germ3 (p : Regular μ f u) (n : Nat) : Germ n (cubeValue μ f) u := by
  induction n generalizing f with
  | zero => exact p.near.imp (fun _ l => l.smooth3)
  | succ n ih =>
    have a := ((p.next p.cubeAbs).germs n).1
    have b := ((p.next p.squareAbs).germs n).2
    exact ⟨_,p.threeStep,a.add (b.add (ih (p.next p.abs)))⟩

theorem Regular.der2 (p : Regular μ f u) :
    Deriv (squareValue μ f) u (real (-2)*cubeValue μ f u) := by
  have a := p.next p.squareAbs
  have b := p.next p.abs
  refine ⟨_,p.twoStep,(a.germs 3).1.add (b.germs 3).2,?_⟩
  apply (a.sum1.add b.sum2).unique
  apply (p.sum3.left (real (-2))).eq
  intro i
  change real (-2)*quot (squareTerms μ f u i) (real (μ i)+u) =
    quot (real 0-squareTerms μ f u i) (real (μ i)+u)+
    quot (quot (real 0-terms μ f u i) (real (μ i)+u)) (real (μ i)+u)
  rw [neg (p.pos i),neg (p.pos i),neg (p.pos i)]
  unfold squareTerms terms
  apply ext <;> simp <;> grind

theorem Regular.der1 (p : Regular μ f u) :
    Deriv (value μ f) u (real (-1)*squareValue μ f u) := by
  rw [show real (-1)*squareValue μ f u=real 0-squareValue μ f u by
    apply ext <;> simp <;> grind]
  exact (p.analytic 3).diff

#print axioms Regular.der2
end Pole
end Bridge
