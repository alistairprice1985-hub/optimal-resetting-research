import CorrectGeometry
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Study (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → Tree R
  a : ∀ i, View (f i)
  Δi : Nat → R
  Δ : R
  ξ : R
  S : R
  ℓ : R
  α : R
  xp : 0<ξ
  square : ξ^2=2
  sp : 0 < S
  ratio : 4*ℓ=3*S
  initial : 8*α=3*S^2
  alpha : 12*α=1
  len : ∀ i, (f i).scaled^2=S^2+(f i).e*Δi i
  eLim : Lim (fun i => (f i).e) 0
  lim : Lim Δi Δ
  hc : CompleteUnit R

namespace Study
variable (a : Study R)
theorem lp : 0 < a.ℓ := by have := a.sp;have := a.ratio;grind

theorem sLim : Lim (fun i => (a.f i).scaled) a.S := by
  intro d p
  apply ((a.eLim.mul a.lim) _ (mul_pos a.sp p)).imp
  intro i h
  have := a.len i
  have := a.sp
  have j : 0 < (a.f i).scaled := by
    apply (mul_lt_mul_iff_of_pos_left (a.f i).ep4).mp
    rw [←(a.f i).length,Semiring.mul_zero]
    exact (a.f i).left.len
  have l := mul_pos (j) p
  have v : 0 < (a.f i).scaled+a.S := by grind
  unfold DiskProof.Close at *
  constructor <;> apply (mul_lt_mul_iff_of_pos_left v).mp <;> grind

theorem basic (i : Nat) :
    a.α ≤ (a.a i).A 1 ∧ (a.a i).A 1 ≤ (a.a i).p ∧
    24*(a.a i).p+(4*(a.a i).ell-3*(a.f i).scaled)^2 ≤ 9*(a.f i).scaled^2 := by
  have := (a.a i).split
  have := sq_nonneg (a:=2*(a.f i).b-1)
  have := a.alpha
  exact ⟨by grind,le_of_lt ((a.a i).gap a.hc),(a.a i).momentBound⟩
theorem moments :
    Lim (fun i => (a.a i).A 1) a.α ∧ Lim (fun i => (a.a i).p) a.α := by
  have s (d : R) (p : 0 < d) := a.sLim.sq.up (show a.S^2<a.S^2+d by grind)
  have := a.initial
  constructor
  all_goals
    intro d p
    apply (s d p).imp
    intro i h
    have := a.basic i
    have := sq_nonneg (a:=4*(a.a i).ell-3*(a.f i).scaled)
    unfold DiskProof.Close
    grind

theorem mass : Lim (fun i => (a.a i).ell) a.ℓ := by
  intro d p
  obtain ⟨j,jp,jd,_⟩ := smaller p p
  obtain ⟨w,wp,l₁,l₂⟩ := smaller jp (show 0<d-j by grind)
  have u := mul_pos wp wp
  apply ((a.sLim w wp).and (a.sLim.sq.up (show a.S^2<a.S^2+w^2 by grind))).imp
  intro i h
  have := a.basic i
  have := a.initial
  have := a.ratio
  let x := 4*(a.a i).ell-3*(a.f i).scaled
  have l : x^2 < 9*w^2 := by unfold x;grind
  have v : -3*w < x ∧ x < 3*w := by
    have z := sq_nonneg (a:=x-3*w)
    have y := sq_nonneg (a:=x+3*w)
    constructor <;> apply (mul_lt_mul_iff_of_pos_left wp).mp <;> grind
  unfold x at v
  unfold DiskProof.Close at *
  grind

theorem mid {m : R} (h : 2*m=1) : Lim (fun i => (a.f i).b) m := by
  intro d p
  have v := mul_pos p p
  have z := a.alpha
  apply (((Lim.const 12).mul a.moments.1).up (show 12*a.α<1+d^2 by grind)).imp
  intro i l
  have := (a.a i).split
  have u := sq_nonneg (a:=2*(a.f i).b-1-d)
  have w := sq_nonneg (a:=2*(a.f i).b-1+d)
  have e : d*m+d*m=d := by rw [show d*m+d*m=d*(2*m) by grind,h];grind
  unfold DiskProof.Close
  constructor <;> apply (mul_lt_mul_iff_of_pos_left p).mp <;> grind

theorem product {m : R} (h : 2*m=1) :
    Lim (fun i => (a.f i).b*(a.f i).c) (m*m) := by
  have j := (Lim.const 1).sub (a.mid h)
  apply ((a.mid h).mul j).congr
  · intro i;rw [show (a.f i).c=1-(a.f i).b by have := (a.f i).split;grind]
  rw [show 1-m=m by grind]

theorem root : 4*a.ℓ=a.ξ := by
  have := a.alpha
  have := a.initial
  have := a.ratio
  have := a.square
  have := a.xp
  have := a.lp
  have e : 0<4*a.ℓ+a.ξ := by grind
  have y : (4*a.ℓ)^2=a.ξ^2 := by rw [a.ratio,a.square];grind
  have j {x z : R} (p : 0<x+z) (h : x^2=z^2) : x=z := by
    exact le_antisymm (YLow.cancel p (by grind)) (YLow.cancel p (by grind))
  exact j e y

theorem xi : 1 < a.ξ := by
  have := a.square
  have := a.xp
  have := sq_nonneg (a:=a.ξ-1)
  by_cases j : a.ξ≤1
  · have := YLow.product (le_of_lt a.xp) (le_of_lt a.xp) j j
    grind
  grind
#print axioms mass
#print axioms mid
end Study
end Correct
