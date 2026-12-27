import RobustRidge

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {D₀ : Nat → R} {v₀ : Nat → R → R} {hc : CompleteUnit R}
open Brouwer

open Robust
variable {Z₀ : Nat → R}

structure Bands (Z : Nat → R) (K : R) (k : Nat) : Prop where
  kp : 0<K
  pos : ∀ i,0<Z i
  drop : ∀ i,Z (i+1)<Z i
  under : ∀ {i}, i≤k → level K (Z i)≤1

namespace Bands
variable (p : Bands Z₀ K k)
include p
theorem levelDown (i : Nat) : level K (Z₀ i)<level K (Z₀ (i+1)) :=
  level_lt p.kp (p.pos _) (p.drop i)

theorem ordered (l : i≤j) : level K (Z₀ i)≤level K (Z₀ j) := by
  induction l with
  | refl => exact le_refl _
  | @step n _ ih => exact le_trans ih (le_of_lt (p.levelDown n))

theorem edge (θ : Nat → R) (i : Nat) : Quiet Z₀ K k θ (level K (Z₀ i)) := by
  intro j _ h
  unfold Within at h
  by_cases u : i≤j
  · have := p.ordered u; grind
  have := p.ordered (show j+1≤i by omega); grind

theorem single (l : Within Z₀ K i r) (j₀ : Within Z₀ K j r) : i=j := by
  unfold Within at *
  by_cases u : i<j
  · have := p.ordered (show i+1≤j by omega); grind
  by_cases a : j<i
  · have := p.ordered (show j+1≤i by omega); grind
  omega

theorem face (h : θ i=0) (ll : level K (Z₀ i)≤r) (uu : r≤level K (Z₀ (i+1))) :
    Quiet Z₀ K k θ r := by
  intro j _ w
  by_cases a : i=j
  · rw [←a,h]
  unfold Within at w
  by_cases u : i<j
  · have := p.ordered (show i+1≤j by omega); grind
  have := p.ordered (show j+1≤i by omega); grind


end Bands
end Ripple

