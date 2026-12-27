import FineWindows
import DepthScale
import GrowthWindow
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

theorem weight (l : 0≤y) (m : 1<x) (b : 1≤s) (c : 1≤a)
    (j : B*r=x^2-1) : B*r≤4*bottom y x s a := by
  have i : 0≤x-1:=by grind
  have :=mul_le_mul_of_nonneg_left c i
  have u : x≤base x s a:=by unfold base;grind
  have f:=mulWeak (show 0≤x by grind) (show 0≤(1:R) by grind) u (show 1≤2*(1+y) by grind)
  have :=mul_le_mul_of_nonneg_left (show x+1≤4*(base x s a*(1+y)) by grind) i
  unfold bottom;grind

theorem Budget.wall (u : Budget n k σ) (g : Growth n H s D d t h B) :
    768*σ^12≤t*σ^9 := by
  have l:=mul_nonneg (le_of_lt u.pos) (cast_nn (R:=R) n)
  have p:=DiskProof.powWeak (show (0:R)≤10^50*σ*(n:R) by grind) u.small 2
  have v : 0<(n:R):=by have :=u.large;grind
  have e:=mul_nonneg (le_of_lt (power_pos u.pos 2)) (sq_nonneg (a:=(n:R)))
  have j : 10^44*768*σ^2*(n:R)^2≤1 := by grind (ematch := 0)
  have :=mul_le_mul_of_nonneg_right j (le_of_lt g.tp)
  have :=congrArg (fun x => 768*σ^2*x) g.price
  have m : 768*σ^2≤t:=by grind (ematch := 0)
  have o:=mul_le_mul_of_nonneg_right m (le_of_lt (power_pos u.pos 9))
  have :=pdrop u.pos u.under (by decide : 11≤12)
  grind (ematch := 0)

theorem Budget.height (u : Budget n k σ) (g : Growth n H s D d t h B)
    (l : 0<r) (p : 1≤12*α) (s : B*r≤4*a) (j : r*(b*M-B)=a*x)
    (v : t*α*σ^9≤x) : (1+σ^12)*B≤b*M := by
  have i:=mul_pos g.tp (show 0<α by grind)
  have :=mul_pos i (power_pos u.pos 9)
  have k:=Depth.modulus l g.bp g.tp p s j
    (le_of_lt (power_pos u.pos 9)) (by grind)
  have :=mul_le_mul_of_nonneg_left (u.wall g) (le_of_lt g.bp)
  grind (ematch := 0)
#print axioms Budget.height

end Fine

end Optical.Taper
