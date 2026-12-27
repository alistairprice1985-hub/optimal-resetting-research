import FineFamily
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

open Brouwer (Box)
theorem full (l : i<k) (τ : Nat → R) (y : R) :
    basis τ k k y=factor (τ i) y^2*basis τ k i y := by
  unfold basis
  suffices e : prodN (fun j => factor (τ j) y^2) k =
      factor (τ i) y^2*prodN (fun j => if i=j then 1 else factor (τ j) y^2) k by
    exact (prodN.congr (u:=fun j => if k=j then 1 else factor (τ j) y^2)
      (fun j h => if_neg (by omega))).trans e
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prodN,prodN]
    by_cases u : i=k
    · subst i
      rw [if_pos rfl,Semiring.mul_one]
      have q:=prodN.congr (k:=k) (u:=fun j => if k=j then 1 else factor (τ j) y^2)
        (v:=fun j => factor (τ j) y^2) (fun j h => if_neg (by omega))
      rw [q];grind
    rw [if_neg u,ih (by omega)];grind

theorem totalAbove (v : ∀ j,j<k → 0≤l j) : 0≤total k l := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => rw [total];exact plus0 (ih (fun j s => v j (by omega))) (v k (by omega))

theorem term (u : i<k) (v : ∀ j,j<k → 0≤l j) : l i≤total k l := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    have d : ∀ j,j<k → 0≤l j:=fun j h => v j (by omega)
    by_cases j : i=k
    · have :=totalAbove d;grind
    have :=ih (by omega) d;have :=v k (by omega);grind

theorem low (u : Budget n k σ) (b₁ : Box k θ) (m : i<k) (e : θ i=1)
    (r : σ≤basis τ k i (τ i)) :
    swing σ τ k θ (τ i)≤ -3*σ^6 := by
  have v:=term (l:=fun j => θ j*basis τ k j (τ i)) m
    (fun j l => mul_nonneg (b₁.2 j l).1 (basisNN _ _ _ _))
  dsimp only at v
  rw [e,Semiring.one_mul] at v
  have q:=mul_le_mul_of_nonneg_left (le_trans r v) (le_of_lt (power_pos u.pos 4))
  have :=mul_le_mul_of_nonneg_left u.tiny (le_of_lt (power_pos u.pos 5))
  have :=power_pos u.pos 5
  unfold swing
  rw [full m,factor,show τ i-τ i=0 by grind]
  grind (ematch := 0)
#print axioms low
end Fine

end Optical.Taper
