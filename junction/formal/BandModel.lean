import BandForm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}

abbrev Test (l : Law T R (fun _ => True)) := {v : T → R // l.ok v}
def inner (l : Law T R (fun _ => True)) (m : R) (f g : Test l) := m*pair l f.val g.val
def unity (l : Law T R (fun _ => True)) : Test l := ⟨_,l.constant 1⟩

namespace Space
variable (p : Space l X)
noncomputable def operator (m : R) (f : Test l) : Test l :=
  ⟨_,l.mul _ _ (l.constant m) (p.image f.property)⟩

theorem compose (m : R) (u v : Test l) : inner l m u (p.operator m v)=
    m*m*pair l u.val (applyK l X low v.val) := by
  change m*l.I (fun i => u.val i*(m*applyK l X low v.val i))=_
  rw [show (fun i => u.val i*(m*applyK l X low v.val i))=
      (fun i => m*(u.val i*applyK l X low v.val i)) by funext i; grind]
  rw [l.factor m (fun i => u.val i*applyK l X low v.val i) (l.mul _ _ u.property (p.image v.property))]
  unfold pair
  grind

noncomputable def form (hc : CompleteUnit R) (hm : 0 < m) (p : Space l X) :
    Cr.Form R (Test l) where
  B := inner l m
  G := p.operator m
  one := unity l
  sum := fun v w => ⟨_,l.add _ _ v.property w.property⟩
  scale := fun t v => ⟨_,l.mul _ _ (l.constant t) v.property⟩
  add := by
    intro v w z
    simp only [inner,pair,show ∀ x y z : R, (x+y)*z=x*z+y*z by intros; grind]
    rw [l.sum _ _ (l.mul _ _ v.property z.property) (l.mul _ _ w.property z.property)]
    grind
  mult := by
    intro c v z
    change m*l.I (fun t => c*v.val t*z.val t)=_
    rw [show (fun t => c*v.val t*z.val t)=(fun t => c*(v.val t*z.val t)) by funext t; grind]
    rw [l.factor _ _ (l.mul _ _ v.property z.property)]
    unfold inner pair
    grind
  symmetric := by
    intro v w
    unfold inner pair
    rw [show (fun t => v.val t*w.val t)=(fun t => w.val t*v.val t) by funext t; grind]
  selfadjoint := by
    intro v w
    rw [p.compose,p.compose]
    exact congrArg _ (le_antisymm (p.le hc v.property w.property) (p.le hc w.property v.property))
  pos := by
    intro v
    have z := l.mono _ _ (l.constant 0) (l.mul _ _ v.property v.property) (by
      intro t _
      have := sq_nonneg (a:=v.val t)
      grind)
    rw [l.value] at z
    exact mul_nonneg (le_of_lt hm) z
  semipos := by
    intro v
    rw [p.compose]
    exact mul_nonneg (mul_nonneg (le_of_lt hm) (le_of_lt hm)) (p.semipositive hc v.property)

#print axioms form
end Space
end Band
