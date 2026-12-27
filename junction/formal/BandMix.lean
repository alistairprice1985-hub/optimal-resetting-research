import BandUnit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}
abbrev Tags (R : Type) [Field R] [LE R] := Bool × UnitR R

structure Mix (m a b : R) : Prop where
  left : 0 < a
  right : 0 < b
  total : a+b=m

namespace Mix
variable (hc : CompleteUnit R) (p : Mix m a b)

theorem pos (p : Mix m a b) : 0 < m := by obtain ⟨_,_,_⟩ := p; grind

noncomputable def blend (l : Law T R (fun _ => True)) (m a b : R)
    (f : Bool × T → R) := m⁻¹*(a*l.I (fun t => f (false,t))+b*l.I (fun t => f (true,t)))

noncomputable def mix (_p : Mix m a b) (l : Law T R (fun _ => True)) :
    Law (Bool × T) R (fun _ => True) where
  ok := fun f => ∀ i, l.ok (fun t => f (i,t))
  I := blend l m a b
  constant := fun _ _ => l.constant _
  add := fun _ _ h q i => l.add _ _ (h i) (q i)
  mul := fun _ _ h q i => l.mul _ _ (h i) (q i)
  value := by
    intro c
    unfold blend
    rw [l.value]
    rw [show a*c+b*c=m*c by have := _p.total; rw [←this]; grind]
    rw [←Semiring.mul_assoc,Field.inv_mul_cancel (by have := _p.pos; grind),Semiring.one_mul]
  sum := by
    intro f g u v
    unfold blend
    rw [l.sum _ _ (u false) (v false),l.sum _ _ (u true) (v true)]
    grind
  factor := by
    intro c f u
    unfold blend
    rw [l.factor _ _ (u false),l.factor _ _ (u true)]
    grind
  mono := by
    intro f g u v e
    have i := mul_le_mul_of_nonneg_left (l.mono _ _ (u false) (v false)
      (fun _ _ => e _ trivial)) (le_of_lt _p.left)
    have j := mul_le_mul_of_nonneg_left (l.mono _ _ (u true) (v true)
      (fun _ _ => e _ trivial)) (le_of_lt _p.right)
    unfold blend
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos_iff.mpr _p.pos))
    grind

theorem parts (p : Mix m a b) (l : Law T R (fun _ => True)) (f : Bool × T → R) :
    m*(p.mix l).I f=a*l.I (fun t => f (false,t))+b*l.I (fun t => f (true,t)) := by
  change m*blend l m a b f=_
  unfold blend
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by have := p.pos; grind),Semiring.one_mul]

theorem space (hc : CompleteUnit R) (p : Mix m a b) {X : Tags R → R}
    (unit : ∀ t, Inside 1 (X t))
    (inc : ∀ i, ∀ x y : UnitR R, x.val ≤ y.val → X (i,x) ≤ X (i,y)) :
    Space (p.mix (unitLaw hc)) X := by
  refine ⟨unit,?_,?_⟩
  · intro f k i
    exact unitMono hc (fun x y h => k _ _ (inc i x y h))
  intro f k
  obtain ⟨M,h,e⟩ := unitBound hc (k false)
  obtain ⟨N,j,v⟩ := unitBound hc (k true)
  refine ⟨M+N,by grind,?_⟩
  rintro ⟨i,t⟩
  cases i
  · have := e t; grind
  have := v t; grind

#print axioms space
end Mix
end Band
