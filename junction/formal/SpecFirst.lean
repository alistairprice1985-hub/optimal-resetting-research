import SpecAbs
import ArborBounded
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
open Spec
variable (p : Segment w L K)
theorem primary : ∃ X, Nonneg L (p.green X).val ∧
    (∃ t, Inside L t ∧ 0<(p.green X).val t) ∧
    ∀ t, Inside L t → (p.tail (p.green X)).val t=p.tau 0*(p.tail X).val t := by
  let Y := p.mode 0
  let X := absTest Y
  have h : p.B Y Y=p.tau 0 := p.modeEnergy 0
  have j := p.tauPos 0
  refine ⟨X,fun _ i => p.absGreen Y i,p.absSomewhere Y (by rw [h]; exact j),?_⟩
  have k : p.Perp (stage p 0).prev X := fun _ v => False.elim v
  have q := (p.tauBest 0).error (stage p 0).eigen k
  let D := Spec.add (p.green X) (-(p.tau 0)) X
  have n : p.A X X=1 := (p.absMass Y).trans (p.modeNorm _)
  have u : p.tau 0 ≤ p.B X X := by rw [←h]; exact p.absEnergy Y
  have zero : p.A D D=0 := by
    apply le_antisymm _ (p.formA.nonneg _)
    apply le_trans q
    rw [n,Semiring.mul_one]
    have := mul_le_mul_of_nonneg_left u (le_of_lt j)
    grind
  intro t i
  have b := p.tailBound D i
  rw [zero] at b
  have z : (p.tail D).val t=0 := by
    by_cases a : (p.tail D).val t=0
    · exact a
    have := sqPos a
    grind
  unfold D at z
  rw [p.addTail _ _ _ i] at z
  grind

theorem firstMode (h : p.poles 0≤s) : Arbor.Mode L (K⁻¹*s) w := by
  obtain ⟨X,nn,⟨y,i,py⟩,k⟩ := p.primary
  let Y := p.green X
  let u := (p.tau 0)⁻¹
  have m : u*p.tau 0=1 := Field.inv_mul_cancel (by have := p.tauPos 0; grind)
  have r : u≤K⁻¹*s := by
    apply (mul_le_mul_iff_of_pos_left p.bound).mp
    rw [←Semiring.mul_assoc,show K*K⁻¹=K⁻¹*K by grind,
      Field.inv_mul_cancel (by have := p.bound; grind),Semiring.one_mul]
    exact h
  have q : Pr L (p.tail X).val (fun t => -(u*w t*Y.val t)) := by
    have j := ((p.tailD Y).scale p.complete u).change (G:=(p.tail X).val) (by
      intro t it
      unfold Y
      rw [k t it,←Semiring.mul_assoc,m,Semiring.one_mul])
    rw [show (fun t => -(u*w t*Y.val t))=(fun t => u* -(w t*Y.val t)) by
      funext t; grind]
    exact j
  exact ⟨u,Y.val,(p.tail X).val,y,r,p.greenD X,q,nn,p.greenL X,p.tailR X,i,py⟩
#print axioms firstMode
end Segment

end Short.RI
