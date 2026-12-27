import ClearData
import JunctionLinkZero
import RegIntegral
import VariationEndpoint
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}

open Prism.JunctionLink
variable {K : R}

theorem origin {hc : CompleteUnit R} {g : UniformMedium b c x y K} (j : Result g hc f) :
    f 0=value (x+y) (x-y) (2*b-1) 0 := by
  obtain ⟨_,_,w,i,l⟩ := g.lengths
  have q : 2*I (I (fun _ : R => (1:R))) 1=1 := by
    have r := (regularC (L:=1) (1:R)).map hc
    have eq := (ofBV r).equalI ((Pr.ident (L:=1) hc).reg hc) hc
      (endpoint zero_le_one) (by intro t h; rw [constantI hc h.1]; grind)
    rw [eq,linearI hc zero_le_one]
    grind
  have k := j.origin
  rw [constantI hc i,constantI hc l] at k
  have d : Reflect.den (x+y) (x-y) 2=8 := by
    unfold Reflect.den
    rw [show 2-2=0 by omega,Semiring.pow_zero,Semiring.pow_zero,
      show ((2:Nat):R)=2 by exact (Semiring.ofNat_eq_natCast _).symm]
    grind
  have h : Reflect.num (x+y) (x-y) (2*b-1) 2=8*f 0 := by
    unfold Reflect.num
    rw [show b=1-c by grind]; grind
  unfold value Reflect.ratio
  rw [show 2*0+2=2 by omega,h,d,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel (a:=(8:R)) (by grind)
  grind

theorem ratioAtZero {hc : CompleteUnit R} {g : UniformMedium b c x y K} (j : Result g hc f)
    {A H B : R → R} (u : Variation.Data
      (shift (left (x+y) (x-y) (2*b-1))) (shift (right (x+y) (x-y) (2*b-1)))
      (bottom (x+y) (x-y)) (value (x+y) (x-y) (2*b-1)) A H B (g.meanTable hc 0))
    (i : 0≤r) : A r-H r=f r*B r := by
  by_cases z : r=0
  · rw [z,u.ra.zero u.ea,u.rc.zero u.ec,u.rb.zero u.eb,origin j]
    exact u.coeff 0
  have p : 0<r := by grind
  rw [j.positive r p,u.ratio r p]

variable {τ : Nat → R}
theorem countInitial (hc : CompleteUnit R) (g : UniformMedium b c x y K) (h : 0<x+y)
    (p : Pattern (x+y) (x-y) (2*b-1))
    (r : Roots (Stationary (g.meanTable hc)) n t τ)
    (z : ∀ i, i<k → value (x+y) (x-y) (2*b-1) i=value (x+y) (x-y) (2*b-1) (i+1)) :
    n+k≤2 := by
  obtain ⟨A,H,B,q⟩ := fitExact hc g h p
  exact q.countWithOrigin hc (g.solved hc).2 (fun _ _ => rfl) r z

#print axioms ratioAtZero
#print axioms countInitial
end Clear

