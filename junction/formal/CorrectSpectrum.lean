import CorrectExpand
import CrLaw
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p q b x r : R}

theorem estimate (l : 0 ≤ x) (u : x ≤ b) (k : 0 ≤ r) :
    1-r*x+r^2*(x*x)-b^3*r^3 ≤ (1+r*x)⁻¹ ∧
    (1+r*x)⁻¹ ≤ 1-r*x+r^2*(x*x) ∧ 1-r*x ≤ (1+r*x)⁻¹ ∧ (1+r*x)⁻¹ ≤ 1 := by
  have e := mul_nonneg k l
  have j : 0 < 1+r*x := by grind
  have h := Field.mul_inv_cancel (a:=1+r*x) (by grind)
  have c := cubeMonotone l u
  have m : 0 ≤ r^3 := by have := mul_nonneg k (mul_nonneg k k); grind
  have n : 0 ≤ x^3 := by have := mul_nonneg l (mul_nonneg l l); grind
  have := mul_le_mul_of_nonneg_right c m
  have := mul_nonneg n m
  have := mul_nonneg (mul_nonneg (le_trans n c) m) e
  have := mul_nonneg e e
  repeat' apply And.intro
  all_goals apply (mul_le_mul_iff_of_pos_left j).mp
  all_goals rw [h]; grind

/-- A probability law on resolvent parameters λ in [0,L]. -/
structure Spectrum (φ : R → Jet R) (p q L : R) where
  law : Cr.Law R R (fun x => 0 ≤ x ∧ x ≤ L)
  nonneg : 0 ≤ L
  coord : law.ok (fun x => x)
  test : ∀ r, 0 ≤ r → law.ok (fun x => (1+r*x)⁻¹)
  value : ∀ r, 0 ≤ r → law.I (fun x => (1+r*x)⁻¹)=(φ r).v
  first : law.I (fun x => x)=p
  second : law.I (fun x => x*x)=q

variable {φ : R → Jet R} {L : R}
namespace Spectrum
variable (s : Spectrum φ p q L)
include s

theorem compare (l : 0 ≤ r) :
    (φ r).v ≤ 1 ∧ 1-p*r ≤ (φ r).v ∧
    1-p*r+q*r^2-L^3*r^3 ≤ (φ r).v ∧ (φ r).v ≤ 1-p*r+q*r^2 := by
  let a := s.law
  have ok (u v w : R) : a.ok (fun x => u+v*x+w*(x*x)) :=
    a.add _ _ (a.add _ _ (a.constant _) (a.mul _ _ (a.constant _) s.coord))
      (a.mul _ _ (a.constant _) (a.mul _ _ s.coord s.coord))
  have u := s.law.mono _ _ (ok (1-L^3*r^3) (-r) (r^2)) (s.test r l) (by
    intro x t
    have := (estimate t.1 t.2 l).1
    grind)
  have v := s.law.mono _ _ (s.test r l) (ok 1 (-r) (r^2)) (by
    intro x t
    have := (estimate t.1 t.2 l).2.1
    grind)
  have w := s.law.mono _ _ (ok 1 (-r) 0) (s.test r l) (by
    intro x t
    have := (estimate t.1 t.2 l).2.2.1
    grind)
  have i := s.law.mono _ _ (s.test r l) (s.law.constant 1) (by
    intro x t
    exact (estimate t.1 t.2 l).2.2.2)
  have k (a b c : R) : s.law.I (fun x => a+b*x+c*(x*x))=a+b*p+c*q := by
    have t := s.law.quadratic s.coord a b c
    rw [s.first,s.second] at t
    exact t
  rw [k,s.value r l] at u v w
  rw [s.value r l,s.law.value] at i
  grind
#print axioms compare
end Spectrum
end Correct
