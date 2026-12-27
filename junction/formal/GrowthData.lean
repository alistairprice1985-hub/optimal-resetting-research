import GrowthBand
import SwitchBMAdd
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}


/-- Dimension-dependent global constants. -/
structure Growth (n : Nat) (H s D d t h B : R) : Prop where
  dim : 2≤n
  big : 2≤(n:R)
  low : 1≤H
  high : H^3≤(n:R)
  sp : 0<s
  dp : 0<d
  tp : 0<t
  hp : 0<h
  bp : 0<B
  span : 8*s=H
  length : 10^12*(n:R)*d=s
  cutoff : D=10^14*(n:R)
  price : 10^44*t*(n:R)^2=1
  scale : 10^8*h=1
  energy : B*t*d^2=1

structure Supply (n : Nat) (s d t α ε e : R) : Prop where
  ep : 0<e
  eps : 0<ε
  tiny : ε≤t
  charge : 17^(n+1)*256*ε≤e
  width : 32*ε≤d*e
  small : 48*e*(8:R)^n≤t*α
  power : 10^30*(t*α)*(n:R)^2≤1
  grid : (120:R)*(n:R)*d≤s
  gamma : 17408*(768*t*α*(n:R)^2)≤1
  lens : ε*(2:R)^(120*n)≤1
  disk : ∀ A : R, A*(2:R)^(100*n)≤1 → 17^(n+1)*A≤e
  attenuation : ∀ E : R → R, Switch.BM.Exponential E →
    (2:R)^(200*n)*E (-s/(2*d))≤ε

theorem Growth.make (n₀ : 2≤n) (l : 1≤H) (u : H^3≤(n:R)) :
    ∃ s D d t h B, Growth n H s D d t h B := by
  have v : 2≤(n:R) := by
    obtain ⟨j,jj⟩ : ∃ j, n=j+1+1 := ⟨n-2,by omega⟩
    rw [jj,Semiring.natCast_succ,Semiring.natCast_succ]
    have := cast_nn (R:=R) j; grind
  have div (x y : R) (a : 0<x) (b : 0<y) : ∃ z, 0<z ∧ x*z=y := by
    refine ⟨x⁻¹*y,mul_pos (inv_pos_iff.mpr a) b,?_⟩
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show x≠0 by grind),Semiring.one_mul]
  obtain ⟨s,p,f⟩ := div 8 H (by grind) (by grind)
  obtain ⟨d,q,g⟩ := div (10^12*(n:R)) s (by grind) p
  have j : 0<(n:R)*(n:R) := mul_pos (by grind) (by grind)
  obtain ⟨t,r,w⟩ := div (10^44*(n:R)^2) 1 (by grind) zero_lt_one
  obtain ⟨h,a,b⟩ := div (10^8) 1 (by grind) zero_lt_one
  obtain ⟨B,c,k⟩ := div (t*d^2) 1 (mul_pos r (by have := mul_pos q q; grind)) zero_lt_one
  exact ⟨s,10^14*(n:R),d,t,h,B,
    ⟨n₀,v,l,u,p,q,r,a,c,f,g,rfl,by grind,b,by grind⟩⟩

#print axioms Growth.make
end Optical.Taper
