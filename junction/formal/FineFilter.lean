import FineFactor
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

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

theorem scaled (d : 0<z) (l : 1≤D*z) (u : norm (x*z)≤y) : norm x≤D*y := by
  have g : 0<D := (mul_lt_mul_iff_of_pos_right d).mp (by grind)
  have :=mul_le_mul_of_nonneg_left l (normNN x)
  rw [normMul,normPos (le_of_lt d)] at u
  have :=mul_le_mul_of_nonneg_left u (le_of_lt g);grind

theorem Arc.loss (v : Arc D a) (r : norm y≤1) (j : norm ((1-a^2)*t)≤1)
    (u : (1-a*y)*x=(y-a)*z+(1-a^2)*(0-y^n*t)) :
    norm (x-factor a y*z)≤D*norm (y^n) := by
  have h:=normSides y
  have e:=v.eq (by grind : y≤1)
  obtain ⟨k,i⟩:=v.den (by grind : y≤1)
  apply scaled k i
  rw [show (x-factor a y*z)*(1-a*y)= -(((1-a^2)*t)*y^n) by grind,
    minus,normMul]
  have :=mul_le_mul_of_nonneg_right j (normNN (y^n))
  grind

def Approx (f : R → R) (n : Nat) (A : R) :=
  ∃ p : Nat → R,stop n p ∧ mass p n≤1 ∧
    ∀ y,norm y≤1 → norm (read p n y-f y)≤A*norm (y^n)

theorem Approx.step (h : Approx f n A) (v : Arc D a) :
    Approx (fun y => factor a y*f y) n (D+A) := by
  obtain ⟨p,_,b,u⟩:=h
  obtain ⟨l,t,o,j,e⟩:=filterStep n p a 0
  obtain ⟨c,s⟩:=v.remaining b j
  refine ⟨l,o,c,?_⟩
  intro y r
  have z:=v.loss r s (e y)
  have d:=mulWeak (normNN _) (normNN _) (v.bound r) (u y r)
  rw [show read l n y-factor a y*f y=(read l n y-factor a y*read p n y)+
    factor a y*(read p n y-f y) by grind]
  apply le_trans (triangle _ _)
  rw [normMul]
  grind

#print axioms Approx.step
end Fine

end Optical.Taper
