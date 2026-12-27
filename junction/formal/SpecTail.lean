import SpecLinear
import RegDelta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K) (X Y : Test L)
theorem partialA (i : Inside L t) :
    0 ≤ J w X X t ∧ J w X X t ≤ p.A X X := by
  have u := (inner p.complete p.speed.variation (le_refl _) i.1 i.2
    (fun x l h => p.nn x ⟨l,le_trans h i.2⟩)).nonneg X
  have v := (inner p.complete p.speed.variation i.1 i.2 (le_refl _)
    (fun x l h => p.nn x ⟨le_trans i.1 l,h⟩)).nonneg X
  unfold dot at u v
  rw [jzero p.complete p.speed.variation (le_of_lt p.len)] at u
  unfold A
  grind

theorem partialCS (i : Inside L t) :
    (J w X Y t)^2 ≤ p.A X X*p.A Y Y := by
  have u := (inner p.complete p.speed.variation (le_refl _) i.1 i.2
    (fun x l h => p.nn x ⟨l,le_trans h i.2⟩)).cs X Y
  unfold dot at u
  simp only [jzero p.complete p.speed.variation (le_of_lt p.len),show ∀ z : R, z-0=z by intro z; grind] at u
  obtain ⟨a,b⟩ := p.partialA X i
  obtain ⟨c,d⟩ := p.partialA Y i
  exact le_trans u (YLow.product a c b d)

theorem squareBound (a : R) (h : ∀ t, Inside L t → (X.val t)^2 ≤ a) :
    p.A X X ≤ a*p.mass := by
  have v := Pr.primitive p.speed.variation p.complete
  have e := (jd p.complete p.speed.variation X X).compare (v.scale p.complete a)
    p.complete (le_refl _) (le_of_lt p.len) (le_refl _) (by
      intro t l u
      have k := mul_le_mul_of_nonneg_left (h _ ⟨l,u⟩) (p.nn _ ⟨l,u⟩)
      unfold mult
      grind)
  rw [jzero p.complete p.speed.variation (le_of_lt p.len),
    p.speed.variation.zero p.complete (le_of_lt p.len)] at e
  unfold A mass
  grind

/-- The square of the mass projection is controlled by a product of the
L² norm of a test and that of its tail integral. -/
theorem interpolation : (p.A X one)^4 ≤ 4*K*p.A X X*p.B X X := by
  have h := p.complete
  have l := le_of_lt p.len
  have e := ((p.tailD X).product (p.tailD X) h).eq h
    ((jm p.speed.variation X (p.tail X)).scale (-2)) (by
    intro t _
    unfold mult flux
    grind)
  have z := e.eqn L (endpoint l)
  rw [p.tailR,p.tailL,(jm p.speed.variation X (p.tail X)).scaleI h (-2) (endpoint l)] at z
  have b : (p.A X one)^2=2*p.A X (p.tail X) := by unfold A J; unfold J at z; grind
  have v := (jd h p.speed.variation (p.tail X) (p.tail X)).compare
    ((jd h (regularC 1) (p.tail X) (p.tail X)).scale h K) h
    (le_refl 0) l (le_refl _) (by
      intro t l u
      have := mul_le_mul_of_nonneg_right (p.upper _ ⟨l,u⟩) (sq_nonneg (a:=(p.tail X).val t))
      unfold mult
      grind)
  rw [jzero h p.speed.variation l,jzero h (regularC 1) l] at v
  have a : p.A (p.tail X) (p.tail X) ≤ K*p.B X X := by unfold A B; grind
  have := le_trans (p.formA.cs X (p.tail X)) (mul_le_mul_of_nonneg_left a (p.formA.nonneg X))
  rw [show (p.A X one)^4=((p.A X one)^2)^2 by grind,b]
  have := mul_le_mul_of_nonneg_left this (show (0:R) ≤ 4 by grind)
  grind

theorem multResidual {X : Test L} (a : 0 < p.A X X) (b : p.A X one=p.A X X)
    (h : p.B X X ≤ s*p.A X X) : (p.A X X)^2 ≤ 4*K*s := by
  have z := p.interpolation X
  rw [b] at z
  have := mul_le_mul_of_nonneg_left h
    (le_of_lt (mul_pos (mul_pos (show (0:R)<4 by grind) p.bound) a))
  apply (mul_le_mul_iff_of_pos_left (mul_pos a a)).mp
  grind
#print axioms multResidual
end Segment

end Short.RI
