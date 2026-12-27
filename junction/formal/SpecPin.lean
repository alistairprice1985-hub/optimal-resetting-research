import SpecEstimate
import SpecRay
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
variable {p : Segment w L K} {V : Test L → Prop} {X Y S : Test L} {H : R}
theorem Estimate.aux (a : p.Estimate s S H) (h : 0<H) (l : p.A X X=1)
    (q : p.A X Y=b*p.A X one)
    (k : p.A (Spec.add (p.green X) (-s) X) (Spec.add (p.green X) (-s) X) ≤ e) :
    let u := s*b-p.A S Y
    u^2*s^2 ≤ e*(2*H*(u^2+p.A Y Y*p.A S S)) := by
  let u := s*b-p.A S Y
  have d (Z : Test L) : (s*p.A X Z-p.A X one*p.A S Z)^2 ≤ e*H*p.A Z Z := by
    apply le_trans (a X Z)
    apply mul_le_mul_of_nonneg_right _ (p.formA.nonneg _)
    rw [show e*H=H*e by grind]
    exact mul_le_mul_of_nonneg_left k (le_of_lt h)
  have j : ((p.A X one)*u)^2 ≤ e*H*p.A Y Y := by
    have z := d Y
    rw [q] at z
    rw [show (p.A X one)*u=s*(b*p.A X one)-p.A X one*p.A S Y by unfold u; grind]
    exact z
  have g := d X
  rw [l,Semiring.mul_one,Semiring.mul_one] at g
  have f := p.formA.cs S X
  rw [l,Semiring.mul_one] at f
  have t := Spec.prodSq j f
  have w := mul_le_mul_of_nonneg_left g (sq_nonneg (a:=u))
  have i : s^2 ≤ 2*((s-p.A X one*p.A S X)^2+(p.A X one*p.A S X)^2) := by
    have := sq_nonneg (a:=s-2*p.A X one*p.A S X)
    grind
  have := mul_le_mul_of_nonneg_left i (sq_nonneg (a:=u))
  change u^2*s^2 ≤ e*(2*H*(u^2+p.A Y Y*p.A S S))
  grind

/-- Fixed linear relations against all admissible tests hold at the
normalized sine solution. This identifies the maximizing vector
without extracting weakly convergent subsequences. -/
theorem Rayleigh.pin (ray : p.Rayleigh V s) (v : p.EigenSpace V) (h : 0<H)
    (a : p.Estimate s S H) (q : ∀ X, p.Perp V X → p.A X Y=b*p.A X one) :
    p.A S Y=s*b := by
  let u := s*b-p.A S Y
  let C := 2*H*(u^2+p.A Y Y*p.A S S)
  have cp : 0<C+1 := by
    have := mul_nonneg (p.formA.nonneg Y) (p.formA.nonneg S)
    have := sq_nonneg (a:=u)
    have z := mul_nonneg (le_of_lt h) (show 0 ≤ u^2+p.A Y Y*p.A S S by grind)
    unfold C
    grind
  have zero : u^2*s^2 ≤ 0 := by
    apply tight cp
    intro e he
    obtain ⟨X,j,l,k⟩ := ray.approx v he
    have t : u^2*s^2 ≤ e*C := a.aux h l (q X j) k
    grind
  by_cases j : u=0
  · unfold u at j; grind
  have := mul_pos (sqPos j) (sqPos (v:=s) (by have := ray.pos; grind))
  grind


theorem Rayleigh.attained (ray : p.Rayleigh V s) (v : p.EigenSpace V) :
    ∃ X, p.Perp V X ∧ p.A X X=1 ∧ p.Eigen s X := by
  have hc := p.complete
  have hl := le_of_lt p.len
  have z := le_of_lt (inv_pos_iff.mpr ray.pos)
  obtain ⟨C,u,c,c0,c1,_⟩ := oscillate hc hl p.speed zero_le_one (le_refl _) z
  obtain ⟨S,g,t,s0,s1,eq⟩ := oscillate hc hl p.speed (le_refl _) zero_le_one z
  have inv := Field.inv_mul_cancel (a:=s) (by have := ray.pos; grind)
  obtain ⟨H,h,a⟩ := p.estimate inv c t c0 c1 s0 s1
  have l : p.A S one=s := by
    have := ray.pin (Y:=one) (b:=1) v h a (by intro X _; grind)
    grind
  have j : p.Perp V S := by
    intro Y y
    have := ray.pin (Y:=Y) (b:=0) v h a (by intro X x; rw [x _ y]; grind)
    grind
  have e : p.Eigen s S := by
    intro b i
    rw [p.greenVal S i,eq _ i]
    have k := l
    unfold A at k
    rw [oneDot] at k
    rw [k]
    have := congrArg (fun z => z*I (I (wt w S.val)) b) inv
    grind
  have pos : 0<p.A S S := by
    have k := p.formA.cs S one
    rw [l] at k
    have := sqPos (v:=s) (by have := ray.pos; grind)
    by_cases m : p.A S S=0
    · rw [m] at k
      grind
    have := p.formA.nonneg S
    grind
  obtain ⟨b,_,k⟩ := p.normal pos
  exact ⟨_,j.mul b,k,e.mul b⟩

#print axioms Rayleigh.attained
end Segment

end Short.RI
