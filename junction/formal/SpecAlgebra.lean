import SpecSequence
import HighArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Spec
theorem sumScale {u v : Nat → R} (h : High.Sum u s) (l : 0<a)
    (e : ∀ n, v n=a*u n) : High.Sum v (a*s) := by
  rw [show v=(fun n => a*u n) from funext e]
  constructor
  · intro n
    rw [Count.sum_scale]
    exact mul_le_mul_of_nonneg_left (h.1 n) (le_of_lt l)
  intro t ht
  exact High.mulSup h.2 l (fun n => by rw [←Count.sum_scale]; exact ht n)

theorem scaledEq (_h : 0<m) (f : 0<K) (i : m*t=K)
    (k : b+K⁻¹*r*(t*b)=a) :
    (m+r)*(K⁻¹*b)=(m*K⁻¹)*a := by
  have e : m*(t*b)=K*b := by rw [←Semiring.mul_assoc,i]
  have l : m*b+r*b=m*a := by
    have z := congrArg (fun x => m*x) k
    have := congrArg (fun x => x*(r*b)) (Field.inv_mul_cancel (a:=K) (by grind))
    have := congrArg (fun x => x*(K⁻¹*r)) e
    grind
  have := congrArg (fun x => K⁻¹*x) l
  grind

theorem startEq (h : 0<m) (f : 0<K) (i : m*t=K)
    (k : b+K⁻¹*r*(t*b)=a) (hr : 0≤r) (j : 0<t) :
    K⁻¹*(a*b)=(a^2*t⁻¹)*(m+r)⁻¹ := by
  have l := scaledEq h f i k
  have z : m*K⁻¹=t⁻¹ := by
    have y : (m*K⁻¹)*t=1 := by
      rw [show m*K⁻¹*t=K⁻¹*(m*t) by grind,i,Field.inv_mul_cancel (by grind)]
    have := congrArg (fun x => x*t⁻¹) y
    have := congrArg (fun x => (m*K⁻¹)*x) (Field.inv_mul_cancel (a:=t) (by grind))
    grind
  rw [z] at l
  have := congrArg (fun x => (a*(m+r)⁻¹)*x) l
  have := congrArg (fun x => K⁻¹*(a*b)*x) (Field.inv_mul_cancel (a:=m+r) (by grind))
  grind

theorem stepEq (h : 0<m) (f : 0<K) (i : m*t=K)
    (k : b+K⁻¹*r*(t*b)=t*a) (hr : 0≤r) :
    K⁻¹*b=a*(m+r)⁻¹ := by
  have l := scaledEq h f i k
  rw [show m*K⁻¹*(t*a)=K⁻¹*(m*t)*a by grind,i,Field.inv_mul_cancel (by grind),Semiring.one_mul] at l
  rw [←l,show (m+r)*(K⁻¹*b)*(m+r)⁻¹=((m+r)⁻¹*(m+r))*(K⁻¹*b) by grind,
    Field.inv_mul_cancel (by grind),Semiring.one_mul]

#print axioms startEq
end Spec

end Short.RI
