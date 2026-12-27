import FineCost
import FineScale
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
variable {F : Nat → Nat → R}

def swing (σ : R) (τ : Nat → R) (k : Nat) (θ : Nat → R) (y : R) :=
  basis τ k k y + 2*σ^6 + (-σ^4)*total k (fun i => θ i*basis τ k i y)

def poly (σ : R) (F : Nat → Nat → R) (k : Nat) (θ : Nat → R) (j : Nat) :=
  F k j + (2*σ^6)*unitRow R j + (-σ^4)*combine k F θ j

structure Rows (τ : Nat → R) (k n : Nat) (F : Nat → Nat → R) : Prop where
  stopAt : ∀ i,stop n (F i)
  mag : ∀ i j,norm (F i j)≤1
  bound : ∀ i y,norm y≤1 →
    norm (read (F i) n y-basis τ k i y)≤2*(k:R)*(n:R)*norm (y^n)

theorem rows (np : 0<n) (s : ∀ i,i<k → Arc (n:R) (τ i)) : ∃ F,Rows τ k n F := by
  have m:=Approx.basisRow np (cast_nn _) s
  let f:=fun i => Classical.choose (m i)
  have h:=fun i => Classical.choose_spec (m i)
  exact ⟨f,fun i => (h i).1,
    fun i j => squareOne (le_trans (massPoint (h i).1 j) (h i).2.1),fun i => (h i).2.2⟩

theorem Rows.stop (h : Rows τ k n F) (np : 0<n) :
    Optical.stop n (poly σ F k θ) := by
  intro i v
  rw [poly,h.stopAt k i v,(unitData np).1 i v,
    sumStop (θ:=θ) (k:=k) (F:=F) (fun j _ => h.stopAt j) i v]
  grind

theorem polyCont (σ : R) (F : Nat → Nat → R) (k i : Nat) :
    Scalar k (Box k) (fun θ => poly σ F k θ i) :=
  (Scalar.const _).add ((Scalar.const _).mul (sumCont (Nat.le_refl _) _ _))

theorem Rows.magRow (h : Rows τ k n F) (u : Budget n k σ)
    (b₁ : Box k θ) (j : Nat) : norm (poly σ F k θ j)≤4 := by
  have a:=unitData (R:=R) u.positive
  have m:=squareOne (le_trans (massPoint a.1 j) a.2.1)
  have s:=weighted (l:=fun i => F i j) b₁ (fun i _ => h.mag i j)
  have v:=le_of_lt (power_pos u.pos 6)
  have w:=le_of_lt (power_pos u.pos 4)
  have d:=mulWeak (normNN _) (normNN _) (show norm (2*σ^6)≤2 by
    rw [normPos (by grind)];have :=DiskProof.powWeak (le_of_lt u.pos) u.under 6;grind) m
  have e:=mulWeak w (normNN _) (le_refl _) s
  unfold poly combine
  apply le_trans (triangle _ _)
  apply le_trans (plus (triangle _ _) (le_refl _))
  rw [normMul,normMul (-σ^4),minus,normPos w]
  have :=h.mag k j;have :=u.fee;grind
#print axioms Rows.magRow
end Fine

end Optical.Taper
