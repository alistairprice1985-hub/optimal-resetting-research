import SpecSequence
import RegFlat
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K)
theorem bessel (Y : Test L) (n : Nat) :
    partialSum (fun i => (p.A Y (p.mode i))^2) n ≤ p.A Y Y := by
  suffices ∃ Z, p.A Z Z+partialSum (fun i => (p.A Y (p.mode i))^2) n=p.A Y Y ∧
      ∀ j, n≤j → p.A Z (p.mode j)=p.A Y (p.mode j) by
    obtain ⟨Z,h,_⟩ := this
    have := p.formA.nonneg Z
    grind
  induction n with
  | zero => exact ⟨Y,by rw [partialSum]; grind,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨Z,h,k⟩ := ih
    refine ⟨Spec.add Z (-(p.A Y (p.mode n))) (p.mode n),?_,?_⟩
    · rw [p.addA,p.aAdd,p.aAdd,p.formA.sym (p.mode n) Z,k n (by omega),p.modeNorm,partialSum]
      grind
    intro j hj
    rw [p.addA,k _ (by omega),p.formA.sym (p.mode n),p.orth (show n<j by omega)]
    grind

theorem stepPair (Y : Test L) (i : Inside L t) :
    p.A ⟨_,ofBV (stepBV L t)⟩ Y=(p.tail Y).val t := by
  change I (mult w ⟨_,ofBV (stepBV L t)⟩ Y) L=J w Y one L-J w Y one t
  rw [oneDot,←stepI p.complete (p.speed.variation.mul Y.property) i]
  congr 2
  funext y
  change w y*stepAt t y*Y.val y=stepAt t y*(w y*Y.val y)
  grind

theorem sumTail (i : Inside L t) (n : Nat) :
    partialSum (fun j => ((p.tail (p.mode j)).val t)^2) n ≤ p.mass := by
  let Z : Test L := ⟨_,ofBV (stepBV L t)⟩
  have q := p.bessel Z n
  have e : (fun j => (p.A Z (p.mode j))^2)=(fun j => ((p.tail (p.mode j)).val t)^2) := by
    funext j
    rw [show p.A Z (p.mode j)=(p.tail (p.mode j)).val t from p.stepPair _ i]
  rw [e] at q
  have b := p.squareBound Z 1 (by
    intro s _
    change (stepAt t s)^2 ≤ 1
    unfold stepAt
    split <;> grind)
  rw [Semiring.one_mul] at b
  exact le_trans q b

theorem tracePrimitive (n : Nat) :
    ∃ F, Pr L F (fun t => partialSum (fun j => ((p.tail (p.mode j)).val t)^2) n)
    ∧ F L-F 0=partialSum p.tau n := by
  induction n with
  | zero => exact ⟨_,Pr.const p.complete 0,by simp only [partialSum]; grind⟩
  | succ n ih =>
    obtain ⟨F,a,b⟩ := ih
    let U := p.tail (p.mode n)
    have x := (jd p.complete (regularC 1) U U).eq p.complete (U.property.mul U.property)
      (by intro t _; unfold mult wt; grind)
    have y := x.eq p.complete (show Reg L (fun t => (U.val t)^2) by
        rw [show (fun t => (U.val t)^2)=(fun t => U.val t*U.val t) by funext t; grind]
        exact U.property.mul U.property)
      (by intro t _; unfold wt; grind)
    refine ⟨_,a.plus y p.complete,?_⟩
    rw [jzero p.complete (regularC 1) (le_of_lt p.len),partialSum]
    have z : J (fun _ => 1) U U L=p.tau n := p.modeEnergy n
    grind

theorem traceBound (n : Nat) : partialSum p.tau n ≤ L*p.mass := by
  obtain ⟨F,a,b⟩ := p.tracePrimitive n
  have q := a.compare ((Pr.ident p.complete).scale p.complete p.mass) p.complete
    (le_refl 0) (le_of_lt p.len) (le_refl _) (by
      intro t i j
      rw [Semiring.mul_one]
      exact p.sumTail ⟨i,j⟩ _)
  grind
#print axioms traceBound
end Segment

end Short.RI
