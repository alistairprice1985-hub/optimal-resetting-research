import PrismCash
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

open Witness
def blend (b c : R) (f g : Map R) : Map R := fun z => real b*f z+real (b*c)*g z

structure Stripe (f : Map R) (a Z B : R) : Prop where
  regular : ∀ z,Slit z → ∀ n,Germ n f z
  size : ∀ z : Bridge.C R,a≤4*z.re → mag z≤2*Z → mag (f (z*z))≤B*(1+mag z)^100

theorem scaledMag (h : mag z₀≤B*w) (p : 0<β) (i : β*w≤1) (q : 0≤B) :
    mag (real β*z₀)≤B := by
  rw [magMul,magReal (le_of_lt p)]
  have := mul_le_mul_of_nonneg_left h (le_of_lt p)
  have := mul_le_mul_of_nonneg_left i q
  grind

theorem Stripe.blend (p : Stripe f₀ a Z (B*w)) (q : Stripe f₁ a Z B)
    (k : 0≤B) (g : 0<β) (h : 0<β*c) (u : β*w≤1) (v : β*c≤1) :
    Stripe (Prism.blend β c f₀ f₁) a Z (2*B) := by
  refine ⟨fun z l n => ((Germ.const _).mul (p.regular _ l n)).add
    ((Germ.const _).mul (q.regular _ l n)),?_⟩
  intro z i j
  have y := mul_nonneg k (High.pow_nn (show 0≤1+mag z by have := magNN z; grind) 100)
  have t := scaledMag (w:=w) (by exact le_trans (p.size _ i j) (by grind)) g u y
  have b := scaledMag (w:=1) (by rw [Semiring.mul_one]; exact q.size _ i j)
    h (by rw [Semiring.mul_one]; exact v) y
  exact le_trans (magAdd _ _) (by grind)

theorem Stripe.envelope (p : Stripe f₀ a Z (2*B))
    (q : Cash (a^2) E L B M k) (hz : 1≤Z) (x : 0<a)
    (b : 1024000*a^2=1) (h : (k:R)≤A) (i : 100≤A) (n N : Nat) :
    Envelope f₀ Z a A E L n N 100 k := by
  have l : a≤1 := sq_le zero_le_one (by grind)
  have := q.amount
  have := q.envelope.1
  refine ⟨⟨x,by grind,l⟩,⟨by grind,q.half.1⟩,⟨q.envelope.2,h,by grind⟩,
    fun _ u => p.regular _ u _,p.regular _ (Or.inl (DiskProof.square x)) _,?_⟩
  intro z t r
  exact le_trans (p.size _ t r) (mul_le_mul_of_nonneg_right q.envelope.1
    (High.pow_nn (show 0≤1+mag z by have := magNN z; grind) _))

theorem weights (u : 0≤w) (h : 0<c) :
    ∃ β,0<β ∧ 0<β*c ∧ β*c≤1 ∧ β*w≤1 ∧ β*w+β*c=1 := by
  have p : 0<w+c := by grind
  have t := inv_pos_iff.mpr p
  have q := Field.inv_mul_cancel (show w+c≠0 by grind)
  have l := mul_nonneg (le_of_lt t) u
  have j := mul_pos t h
  exact ⟨_,t,j,by grind,by grind,by grind⟩

#print axioms Stripe.envelope

end Prism
