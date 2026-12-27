import SpecMixture
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Spec
open Classical in
noncomputable def modulus (x : R) := if 0≤x then x else -x

theorem modulusReg (X : Test L) : Reg L (fun t => modulus (X.val t)) := by
  intro e he
  obtain ⟨F,k⟩ := X.property e he
  refine ⟨F,k.inc,?_⟩
  intro a b i h j
  have := k.diff a b i h j
  unfold modulus
  split <;> split <;> grind

noncomputable def absTest (X : Test L) : Test L := ⟨_,modulusReg X⟩

theorem modBounds (X : Test L) (t : R) :
    0≤(absTest X).val t ∧ -(absTest X).val t≤X.val t ∧ X.val t≤(absTest X).val t := by
  change 0≤modulus (X.val t) ∧ -modulus (X.val t)≤X.val t ∧ X.val t≤modulus (X.val t)
  unfold modulus
  split <;> grind

end Spec
namespace Segment
open Spec
variable (p : Segment w L K) (X : Test L)
theorem absMass : p.A (absTest X) (absTest X)=p.A X X := by
  unfold A J
  apply (jm p.speed.variation _ _).equalI (jm p.speed.variation X X) p.complete
    (endpoint (le_of_lt p.len))
  intro t _
  change w t*modulus (X.val t)*modulus (X.val t)=_
  unfold mult modulus
  split <;> grind

theorem absTail (h : Inside L t) :
    -(p.tail (absTest X)).val t ≤ (p.tail X).val t ∧
      (p.tail X).val t ≤ (p.tail (absTest X)).val t := by
  have u := (p.tailD (absTest X)).compare (p.tailD X) p.complete h.1 h.2 (le_refl _) (by
    intro x i j
    have := mul_le_mul_of_nonneg_left (modBounds X x).2.2 (p.nn _ ⟨le_trans h.1 i,j⟩)
    grind)
  have v := (p.tailD X).compare ((p.tailD (absTest X)).scale p.complete (-1))
    p.complete h.1 h.2 (le_refl _) (by
      intro x i j
      have := mul_le_mul_of_nonneg_left (modBounds X x).2.1 (p.nn _ ⟨le_trans h.1 i,j⟩)
      grind)
  rw [p.tailR,p.tailR] at u v
  grind

theorem absEnergy : p.B X X ≤ p.B (absTest X) (absTest X) := by
  have v := regularC (L:=L) 1
  have e := (jd p.complete v (p.tail X) (p.tail X)).compare
    (jd p.complete v (p.tail (absTest X)) (p.tail (absTest X))) p.complete
    (le_refl _) (le_of_lt p.len) (le_refl _) (by
      intro t i j
      have h := p.absTail X ⟨i,j⟩
      have := bdd (by grind : 0≤(p.tail (absTest X)).val t) h
      unfold mult; grind)
  rw [jzero p.complete v (le_of_lt p.len),jzero p.complete v (le_of_lt p.len)] at e
  unfold B
  grind

theorem absGreen (h : Inside L t) : 0≤(p.green (absTest X)).val t := by
  have e := rise p.complete (p.greenD (absTest X)) (le_refl 0) h.1 h.2 (by
    intro z i j
    have := p.absTail X ⟨i,le_trans j h.2⟩
    grind)
  rw [p.greenL] at e
  exact e

theorem absSomewhere (h : 0<p.B X X) :
    ∃ t, Inside L t ∧ 0<(p.green (absTest X)).val t := by
  apply Classical.byContradiction
  intro n
  have m : ∀ t, Inside L t → (p.green (absTest X)).val t=0 := by
    intro t i
    have : ¬0<(p.green (absTest X)).val t := fun z => n ⟨_,i,z⟩
    have := p.absGreen X i
    grind
  have v := p.squareBound (p.green (absTest X)) 0 (by intro t i; rw [m _ i]; grind)
  have k : p.A (p.green (absTest X)) (p.green (absTest X))=0 :=
    le_antisymm (by grind) (p.formA.nonneg _)
  have e := p.formA.cs (p.green (absTest X)) (absTest X)
  rw [p.greenA _ (absTest X),k] at e
  have := lt_of_lt_of_le h (p.absEnergy X)
  have := mul_pos this this
  grind

#print axioms absSomewhere
end Segment

end Short.RI
