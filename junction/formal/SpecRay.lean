import SpecLinear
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
variable (p : Segment w L K) (V : Test L → Prop)
structure Rayleigh (s : R) : Prop where
  pos : 0<s
  bound : ∀ X, p.Perp V X → p.B X X ≤ s*p.A X X
  near : ∀ e, 0<e → ∃ X, p.Perp V X ∧ p.A X X=1 ∧ s ≤ p.B X X+e

theorem chooseRay (a : ∃ X, p.Perp V X ∧ 0<p.A X X ∧ 0<p.B X X) :
    ∃ s, p.Rayleigh V s := by
  let T := fun t => ∃ X, p.Perp V X ∧ p.A X X=1 ∧ p.B X X=t
  obtain ⟨X,x,u,v⟩ := a
  obtain ⟨q,d,l⟩ := p.normal u
  have pq : 0<p.B (Spec.mul q X) (Spec.mul q X) := by
    rw [p.mulB,p.bMul]
    exact mul_pos d (mul_pos d v)
  have w : T (p.B (Spec.mul q X) (Spec.mul q X)) := ⟨_,x.mul q,l,rfl⟩
  have h := mul_pos p.len p.massPositive
  obtain ⟨s,high,low⟩ := High.boundedLub p.complete (fun z => z=0 ∨ T z)
    (Or.inl rfl) h (by
      rintro z (hz|⟨Y,_,k,rfl⟩)
      · grind
      have zz := p.bounded Y
      rw [k,Semiring.mul_one] at zz
      exact ⟨p.formB.nonneg _,zz⟩)
  have hs := lt_of_lt_of_le pq (high _ (Or.inr w))
  refine ⟨s,hs,?_,?_⟩
  · intro Y y
    by_cases m : 0<p.A Y Y
    · obtain ⟨a,f,g⟩ := p.normal m
      have r := high (p.B (Spec.mul a Y) (Spec.mul a Y)) (Or.inr ⟨_,y.mul _,g,rfl⟩)
      rw [p.mulB,p.bMul] at r
      rw [p.mulA,p.aMul] at g
      have := congrArg (fun c => s*c) g
      apply (mul_le_mul_iff_of_pos_left (mul_pos f f)).mp
      grind
    have := p.bounded Y
    have b : p.A Y Y=0 := by have := p.formA.nonneg Y; grind
    rw [b] at this ⊢
    grind
  intro e he
  by_cases f : ∃ z, T z ∧ s ≤ z+e
  · obtain ⟨_,⟨Y,y,k,rfl⟩,m⟩ := f
    exact ⟨Y,y,k,m⟩
  have b : ∀ z, T z → z ≤ s-e := by
    intro z hz
    by_cases g : s ≤ z+e
    · exact False.elim (f ⟨z,hz,g⟩)
    grind
  have r := b _ w
  have := low (s-e) (by
    rintro z (g|g)
    · grind
    exact b z g)
  grind

variable {p V} {X : Test L}
theorem Rayleigh.normOp (h : p.Rayleigh V s) (k : p.EigenSpace V) (x : p.Perp V X) :
    p.A (p.green X) (p.green X) ≤ s*p.B X X := by
  have r := p.formB.cs X (p.green X)
  rw [←p.greenA X (p.green X)] at r
  have n := p.formB.nonneg X
  have e := mul_le_mul_of_nonneg_left (h.bound _ (x.green k)) n
  by_cases a : 0<p.A (p.green X) (p.green X)
  · apply (mul_le_mul_iff_of_pos_left a).mp
    grind
  have := mul_nonneg (le_of_lt h.pos) n
  grind

theorem Rayleigh.error (h : p.Rayleigh V s) (k : p.EigenSpace V) (x : p.Perp V X) :
    let D := Spec.add (p.green X) (-s) X
    p.A D D ≤ s*(s*p.A X X-p.B X X) := by
  dsimp only
  rw [p.addA,p.aAdd,p.aAdd,p.formA.sym X (p.green X),p.greenA X X]
  have := h.normOp k x
  grind

theorem Rayleigh.approx (h : p.Rayleigh V s) (k : p.EigenSpace V) (he : 0<e) :
    ∃ X, p.Perp V X ∧ p.A X X=1 ∧
      p.A (Spec.add (p.green X) (-s) X) (Spec.add (p.green X) (-s) X) ≤ e := by
  obtain ⟨X,x,a,b⟩ := h.near _ (mul_pos he (inv_pos_iff.mpr h.pos))
  refine ⟨X,x,a,le_trans (h.error k x) ?_⟩
  rw [a,Semiring.mul_one]
  have := mul_le_mul_of_nonneg_left b (le_of_lt h.pos)
  have := congrArg (fun z => z*e) (Field.inv_mul_cancel (a:=s) (by have := h.pos; grind))
  grind

#print axioms Rayleigh.approx
end Segment

end Short.RI
