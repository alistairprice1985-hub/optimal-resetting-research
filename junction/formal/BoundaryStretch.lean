import SmoothAccuracy
import OpticMass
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

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

open Lens Correct.Barrier DiskProof Short.Taylor
variable {P Q : R → Bridge.C R} {Z : Bridge.C R} {U : Map R} {ε : R}

theorem stretch (hc : CompleteUnit R) (a : CP L P Q) (j : 0<b) (l : b*X=L) :
    CP X (fun t => P (b*t)) (fun t=>real b*Q (b*t)) := by
  obtain ⟨m,n,u,v,s⟩:=a
  refine ⟨_,_,expandPr hc u j l,expandPr hc v j l,?_⟩
  intro t x y
  obtain ⟨h,k⟩:=s (b*t) (mul_pos j x) (by rw [←l]; exact mul_lt_mul_of_pos_left y j)
  simp only [mulRe,mulIm,realRe,realIm,h,k]
  grind

theorem stretchIV (hc : CompleteUnit R) (a : IV w L Z P Q) (j : 0<b) (l : b*X=L) :
    IV (physical b w) X Z (fun t=>P (b*t)) (fun t=>real b*Q (b*t)) := by
  refine ⟨stretch hc a.position j l,?_⟩
  apply (Lens.scale hc (stretch hc a.velocity j l) (real b)).change
  intro t _ _
  unfold physical
  apply Bridge.ext <;>simp <;>grind

theorem stretchOde (hc : CompleteUnit R) (a : Ode Z B w L P Q) (j : 0<b) (l : b*X=L) :
    Ode Z B (physical b w) X (fun t=>P (b*t)) (fun t=>real b*Q (b*t)) := by
  refine ⟨stretch hc a.first j l,?_⟩
  apply (Lens.scale hc (stretch hc a.second j l) (real b)).change
  intro t _ _
  unfold physical
  apply Bridge.ext <;>simp <;>grind

theorem stretchAccuracy (hc : CompleteUnit R) (j : 0<b) (l : b*X=L)
    (a : Accuracy B d X c ε (physical b w) p m) :
    Accuracy B d L (b*c) ε w p m := by
  intro u z h F G v i k
  have w₀:=a u z h _ _ (stretchOde hc v j l) (by rw [Semiring.mul_zero,i])
    (by rw [l,k];apply Bridge.ext <;> simp <;>grind)
  rw [Semiring.mul_zero,show real c*(real 0-real b*G 0)=real (b*c)*(real 0-G 0) by
    apply Bridge.ext <;>simp <;>grind] at w₀
  exact w₀

theorem undo (i : a*b=1) (f : R → R) : physical a (physical b f)=f := by
  funext x
  unfold physical
  rw [show b*(a*x)=x by rw [show b*(a*x)=a*b*x by grind,i,Semiring.one_mul],
      show a^2*(b^2*f x)=(a*b)^2*f x by grind,i]
  grind

#print axioms stretchAccuracy
#print axioms stretchIV
end Boundary

end Optical.Taper
