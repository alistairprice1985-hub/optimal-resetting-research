import RegMass
import RegLeaf
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Edge.passive (p : Edge w L r 0 f g) (s : Density L w) (hr : 0 ≤ r)
    (k : g L=0) (hx : Inside L x) : f x*g x ≤ 0 := by
  obtain ⟨h,d,l⟩ := p.second
  have hc := p.complete
  have y := rise hc (p.first.product d hc) hx.1 hx.2 (le_refl _) (by
    intro t i j
    have v : Inside L t := ⟨le_trans hx.1 i,j⟩
    have := mul_nonneg (mul_nonneg (le_trans zero_le_one (s.floor t v)) hr)
      (sq_nonneg (a:=f t))
    have := sq_nonneg (a:=g t)
    unfold flux
    rw [l t v]
    grind)
  rw [k] at y
  grind

theorem Edge.nonnegative (p : Edge w L r 0 f g) (s : Density L w) (hr : 0 ≤ r)
    (k : g L=0) (a : 0 ≤ f 0) (hx : Inside L x) : 0 ≤ f x := by
  by_cases e : f x < 0
  · have hc := p.complete
    obtain ⟨t,⟨i,j⟩,z⟩ := ((p.first.restrict hx.2).scale hc (-1)).crossing hc hx.1
      (y:=0) (by grind) (by grind)
    have := rise hc ((p.first.product p.first hc).scale hc (-1)) i j hx.2 (by
      intro v l h
      have := p.passive s hr k (x:=v) ⟨le_trans i l,le_trans h hx.2⟩
      unfold flux
      grind)
    rw [show f t=0 by grind] at this
    have := mul_pos_of_neg_of_neg e e
    grind
  grind

namespace Solver
variable {d : Segment w L K} (p : Solver d)

theorem rhoPositive (hr : 0 ≤ r) : 0 < p.model.rho r := by
  have k := (d.formA.shift d.formB hr).cs (p.f r) one
  have j := (d.formA.shift d.formB hr).nonneg (p.f r)
  rw [p.law hr one,p.law hr (p.f r),d.oneA] at k
  rw [p.law hr (p.f r)] at j
  change 0 < d.A (p.f 0) (p.f r)
  rw [p.f0]
  have := mul_pos d.massPositive d.massPositive
  by_cases a : d.A one (p.f r)=0
  · rw [a] at k
    grind
  grind

theorem nn (hr : 0 ≤ r) (hx : Inside L x) : 0 ≤ (p.f r).val x := by
  obtain ⟨_,j,t,k,_⟩ := p.traces hr
  exact j.nonnegative d.speed hr k (by rw [t]; exact zero_le_one) hx

theorem tail_nn (hr : 0 ≤ r) (hx : Inside L x) : 0 ≤ (d.tail (p.f r)).val x := by
  have h := rise d.complete ((d.tailD (p.f r)).scale d.complete (-1))
    hx.1 hx.2 (le_refl _) (by
      intro y i j
      have v : Inside L y := ⟨le_trans hx.1 i,j⟩
      have := mul_nonneg (d.nn y v) (p.nn hr v)
      grind)
  rw [d.tailR] at h
  grind

#print axioms rhoPositive
#print axioms nn
end Solver

end Short.RI
