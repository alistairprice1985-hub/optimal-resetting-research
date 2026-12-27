import ArmAbsSingle
import ArmAbsCount
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
theorem Data.oneRise (hc:CompleteUnit R) (d:Data f)
    (v:d.p=d.q ∨ d.p= -d.q) (i:Nat) : 0<jump (d.q^2*d.q^2) d.inc i := by
  have e : 0<jump (d.q^2) (jump (d.q^2) (norm d.a)) i :=
    (pairStencil _ _ i).pos d (fun k=>pairSigns hc d.qp v k i)
  have a (j:Nat) : norm (den d.q d.p) (j+1)=d.q^2*norm (den d.q d.p) j := by
    rw [normalized,normalized,show 2*(j+1)=2*j+2 by omega]
    rcases v with h|h
    · rw [h,Semiring.pow_add];grind
    rw [h,Reflect.powEven,Semiring.pow_add (-d.q),Reflect.powEven,Semiring.pow_add];grind
  have b (j:Nat) : d.inc j=jump (d.q^2) (norm d.a) j * norm (den d.q d.p) j := by
    rw [Data.inc,wg,a,jump];grind
  -- The first-order recurrence acts on inc normalized by the positive denominator.
  have := mul_pos e (d.nbp (i+1))
  rw [jump,b,b,a]
  rw [jump,a] at this
  grind

theorem Data.single (hc:CompleteUnit R) (d:Data (m 0)) (lad:∀ n,Ladder m n)
    (r:Roots (Stationary m) n t F) (v:d.p=d.q ∨ d.p= -d.q)
    (flat:∀ i,i<k → d.v i=d.v (i+1)) : n+k≤1 := by
  obtain ⟨ℓ,_,l,u⟩ := d.force hc lad r flat
  by_cases a:n+k≤1
  · exact a
  have := u 0 (by omega)
  have := u 1 (by omega)
  obtain ⟨i,_,_,h⟩ := fall (U:=d.inc) (l 0 (by omega)) (mul_nonneg (sq_nonneg (a:=d.q)) (sq_nonneg (a:=d.q))) (by grind) (by grind)
  exact False.elim (not_lt_of_ge h (d.oneRise hc v i))
#print axioms Data.single
end ArmAbs
