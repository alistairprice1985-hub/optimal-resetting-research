import Lens
import Growth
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

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}

theorem attenuation (G₀ : Join.Grid E₀ n (t*α) d s L (ε/2))
    (w : Supply n s d t α ε e) (i : 1≤x*d) :
    E₀ (-2*(G₀.h*d)*x)^G₀.k≤ε/2 ∧ 16*(ε/2)≤1 := by
  have j:=G₀.setup.exp
  have b:=G₀.setup.dp
  have g (a : Nat) : 1≤(2:R)^a := by
    have z:=High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le a)
    rw [Semiring.pow_zero] at z;exact z
  constructor
  · rw [Lens.powerEq j]
    apply le_trans _ (show E₀ (-s/(2*d))≤ε/2 by
      have v:=High.pow_mono (show (1:R)≤2 by grind) (show 1≤200*n by have :=G₀.hn;omega)
      have :=mul_le_mul_of_nonneg_right v (le_of_lt (j.pos (-s/(2*d))))
      have :=w.attenuation _ j
      grind)
    apply j.mono
    apply (mul_le_mul_iff_of_pos_right (show 0<2*d by grind)).mp
    have hv : -s/(2*d)*(2*d) = -s := by
      rw [Field.div_eq_mul_inv,Semiring.mul_assoc (-s),Field.inv_mul_cancel (show 2*d≠0 by grind),Semiring.mul_one]
    rw [hv]
    have :=mul_le_mul_of_nonneg_left i (le_of_lt G₀.sp)
    have :=congrArg (fun v => v*(x*d)) G₀.span
    dsimp only at this
    have :=G₀.sp
    grind
  have v:=High.pow_mono (show (1:R)≤2 by grind) (show 4≤120*n by have :=G₀.hn;omega)
  have :=mul_le_mul_of_nonneg_left v (le_of_lt w.eps)
  have :=w.lens;grind

#print axioms attenuation
end Fine

end Optical.Taper
