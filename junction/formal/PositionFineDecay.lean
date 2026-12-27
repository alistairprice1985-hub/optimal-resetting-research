import FixedEndMain
import GrowthData

/-! Accuracy on the real axis for the fixed-position grid. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

open DiskProof

def precision (n : Nat) : R := ((2:R)^(120*n))⁻¹

theorem powOne (j : Nat) : 1≤(2:R)^j := by
  have h:=High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le j)
  rw [Semiring.pow_zero] at h
  exact h

theorem precisePos (n : Nat) : 0<precision (R:=R) n :=
  inv_pos_iff.mpr (lt_of_lt_of_le zero_lt_one (powOne _))

theorem pay (hn : 0<n) (w : Supply n s d t α ε e) :
    1000*precision n≤e ∧ 200*precision (R:=R) n≤1 := by
  have l:=Lens.dyadic (R:=R) n hn
  have a:=l.2.2
  unfold Lens.tolerance at a
  have p:=precisePos (R:=R) n
  have u:=mul_le_mul_of_nonneg_left (powOne (R:=R) (100*n)) (le_of_lt p)
  have h : 1000*precision n*(2:R)^(100*n)≤1 := by
    unfold precision at *
    grind (ematch := 0)
  have j:=w.disk _ h
  have z:=High.pow_mono (show (1:R)≤17 by grind) (Nat.zero_le (n+1))
  rw [Semiring.pow_zero] at z
  have :=mul_le_mul_of_nonneg_right z (show 0≤1000*precision (R:=R) n by grind)
  constructor <;> grind (ematch := 0)

theorem reserve (w : ε*(2:R)^(120*n)≤1) : ε≤precision n := by
  have a:=lt_of_lt_of_le zero_lt_one (powOne (R:=R) (120*n))
  apply (mul_le_mul_iff_of_pos_right a).mp
  unfold precision
  rw [Field.inv_mul_cancel (show (2:R)^(120*n)≠0 by grind)]
  exact w

theorem attenuate (G : Join.Grid E₀ n z d s L ε) (cells : 120*(n:R)*d≤s) (i : 1≤x*d) :
    E₀ (-2*(G.h*d)*x)^G.k≤precision n := by
  have l : ((120*n:Nat):R)≤(G.k:R)*G.h := by
    rw [Semiring.natCast_mul,show ((120:Nat):R)=120 by grind]
    exact Lens.enoughCells G cells
  have e:=G.setup.exp
  have b:=powWeak (show (0:R)≤2 by grind) (show 2≤E₀ 1 by have := e.lower 1;grind) (120*n)
  have q:=mul_le_mul_of_nonneg_left i
    (mul_nonneg (cast_nn G.k) (le_of_lt G.setup.clock.pos))
  have j:=lt_of_lt_of_le zero_lt_one (powOne (R:=R) (120*n))
  apply (mul_le_mul_iff_of_pos_left j).mp
  unfold precision
  rw [Field.mul_inv_cancel (show (2:R)^(120*n)≠0 by grind),Lens.powerEq e]
  apply le_trans (mul_le_mul_of_nonneg_right b (le_of_lt (e.pos _)))
  rw [Lens.powerEq e,←e.add,←e.zero]
  apply e.mono
  rw [e.zero]
  have :=cast_nn (R:=R) (120*n)
  grind (ematch := 0)

#print axioms pay
#print axioms attenuate

end Precise
end Optical.Taper.Fixed

