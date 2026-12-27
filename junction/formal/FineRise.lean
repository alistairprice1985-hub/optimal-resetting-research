import FineSwing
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

open Brouwer (Box Scalar)
variable {F₀ : Nat → Nat → R}

structure Centres (n k : Nat) (σ : R) (τ : Nat → R) : Prop where
  arc : ∀ i,i<k → Arc (n:R) (τ i)
  close : ∀ i,i<k → (τ i)^n≤σ^30
  deep : ∀ i,i<k → σ≤basis τ k i (τ i)
  sep : ∀ i j,i<j → j<k → τ i+4*σ≤τ j

theorem rise (u : Budget n k σ) (a : Centres n k σ τ) (h : Rows τ k n F₀)
    (m : Base S n z g p) (v : 0<z) (b₁ : Box k θ) (r : norm y≤1)
    (sy : S y) (q₁ : Clear τ k σ θ y) (j₁ : -z*σ^10≤x) :
    z*σ^9≤g y+x+read (shift p z σ F₀ k θ) (2*n) y := by
  unfold shift
  rw [readAdd,readScale,readScale]
  exact upSwing u v j₁ (m.low _ sy) (h.error u b₁ r) (high u b₁ a.arc r q₁)

theorem fall (u : Budget n k σ) (a : Centres n k σ τ) (h : Rows τ k n F₀)
    (m : Base S n z g p) (v : 0<z) (b₁ : Box k θ) (l : i<k) (sy : S (τ i))
    (q₁ : θ i=1) (j₁ : x≤z*σ^10) :
    g (τ i)+x+read (shift p z σ F₀ k θ) (2*n) (τ i)<0 := by
  have o:=a.arc i l
  have r : norm (τ i)≤1:=by rw [normPos o.lo];exact le_of_lt o.hi
  have e:=h.error u b₁ r
  have nn (m : Nat) : 0≤(τ i)^m := by
    induction m with
    | zero => rw [Semiring.pow_zero];exact zero_le_one
    | succ m ih => rw [Semiring.pow_succ];exact mul_nonneg ih o.lo
  rw [normPos (nn n)] at e
  unfold shift
  rw [readAdd,readScale,readScale]
  exact downSwing u v j₁ (top u m sy o v (a.close i l))
    (le_trans e (a.close i l)) (low u b₁ l q₁ (a.deep i l))
#print axioms rise
#print axioms fall
end Fine

end Optical.Taper
