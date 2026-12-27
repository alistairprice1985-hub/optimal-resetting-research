import DepthRoots
import SmoothSelect
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}
namespace Depth
variable {qs : List R}

open Short FarArm
def Nondegenerate (f : R→R) (qs : List R) :=
  ∃ F : R→YLow.Jet R, Curve F ∧ (∀r,0≤r→ f r=val F r) ∧
    ∀a∈qs,0<a ∧ (F a).d=0 ∧ 0<(F a).dd

theorem curv (hc : CompleteUnit R) (pb : 0<b) (pB : 0<B) (pt : 0<t) (px : 0<x)
    (l : x<a) (r : a<y) (nd : qs.Nodup) (m : a∈qs) (e : B=b*f a)
    (p : Control b B t x y qs f)
    (i : Short.D F g) (j : Short.D g G) (v : ∀r,0≤r→ f r=F r) :
    0<a ∧ g a=0 ∧ 0<G a := by
  obtain ⟨k,h,d,u,f₀,f₁,f₂⟩:=curvy nd m
  let W:=768*(32*t)^(2*qs.length)
  have pw : 0<W:=mul_pos (by grind) (power_pos (by grind) _)
  have s:= (scale d (B*t)).sub (scale ((scale i b).sub (Short.D.const B)) W)
  have s':=(scale u (B*t)).sub (scale ((scale j b).sub (Short.D.const 0)) W)
  obtain ⟨δ,hd,hl,hr⟩:=smaller (show 0<a-x by grind) (show 0<y-a by grind)
  have pa:=lt_trans px l
  have a₀ : Touch (fun z=> B*t*prod qs z-W*(b*F z-B)) a δ 0:=by
    refine ⟨?_,hd,le_refl _,?_⟩
    · rw [f₀,←v _ (le_of_lt pa),←e];grind
    intro z i k
    have bound (z : R) (hl : x<z) (hr : z<y) : B*t*prod qs z≤W*(b*F z-B) := by
      rw [←v _ (le_of_lt (lt_trans px hl))]
      exact p _ hl hr
    have m:=bound (a+z) (by grind) (by grind)
    have n:=bound (a-z) (by grind) (by grind)
    grind (ematch := 0)
  have c:=a₀.critical pa s
  have d:=a₀.down hc pa s s'
  rw [f₁] at c
  have b₀:=mul_pos pw pb
  have z₀:=mul_pos (mul_pos pB pt) f₂
  refine ⟨pa,?_,?_⟩
  · have cancel {w a:R} (p : 0<w) (h : w*a=0) : a=0:=by
      apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left p).mp <;>grind
    exact cancel b₀ (by rw [Semiring.mul_assoc];grind (ematch := 0))
  by_cases p₀ : 0<G a
  · exact p₀
  have :=mul_nonpos_of_nonneg_of_nonpos (le_of_lt b₀) (show G a≤0 by grind)
  grind (ematch := 0)
#print axioms curv
end Depth

end Optical.Taper
