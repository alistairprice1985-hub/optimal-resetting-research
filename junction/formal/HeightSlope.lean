import FixedBase
import MomentsRenewal

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments Arbor
namespace Prism.Horizon.Height
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p a b c d e x y z Z r t s w v A B K D H L M q u δ : R} {n i j k : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R} {τ : Nat → R}
variable {P S V W X Y : R → Jet R} {U₀ V₀ W₀ X₀ Y₀ : Jet R}

theorem unshifted (h : Short.D f g) : Der f g := by
  intro x p
  obtain ⟨s,u,W,b,q⟩:=h.jet x (le_of_lt p)
  obtain ⟨t,l,i,j⟩:=smaller u p
  exact ⟨t,l,W,b,fun a k v=>q a (by grind) (by grind) (by grind)⟩

theorem slopePath (hc : CompleteUnit R) (p : PathFactor S) (tp : 0<t) :
    (S 0).v≤(S t).v ∧ (S t).v-(S 0).v≤t*(S t).d := by
  obtain ⟨x,u,h,q⟩:=BarrierCap.secant p.diff hc (le_refl _) tp
  have m := BarrierCap.nondecreasing p.twice hc (le_of_lt u) h
    (fun r hr=>(p.signs r hr).2.2)
  change (S x).d≤(S t).d at m
  change (t-0)*(S x).d=(S t).v-(S 0).v at q
  have := mul_le_mul_of_nonneg_left m (le_of_lt tp)
  exact ⟨BarrierCap.pathRise hc p (le_refl _) tp,by grind⟩

theorem slopeArm {q : Short.RI.Segment w₁ L K} (p : Short.RI.Solver q)
    (tp : 0<t) :
    -(p.model.X t).d ≤ L*I w₁ L*(p.model.X t).v := by
  let g:=p.model
  have l:=g.base t (le_of_lt tp) (g.f t)
  have z:=mul_nonneg (le_of_lt tp) (g.b.nonneg (g.f t))
  have v:=g.op (g.f t)
  have u:=mul_nonneg g.c z
  change -(-g.B (g.f t) (g.f t))≤g.C*g.A (g.f 0) (g.f t)
  rw [←l]
  grind

theorem slopeSingle (tp : 0<t) (h : a≤b) (j : b-a≤t*d) (xp : 0≤x)
    (u : 0≤x+t*y) : a*y≤d*x+b*y := by
  have e:=mul_le_mul_of_nonneg_right j xp
  have l:=mul_nonneg (show 0≤b-a by grind) u
  have z:=mul_le_mul_of_nonneg_left e (le_of_lt tp)
  exact (mul_le_mul_iff_of_pos_left tp).mp (by grind)

#print axioms slopeArm
#print axioms slopePath

end Prism.Horizon.Height
