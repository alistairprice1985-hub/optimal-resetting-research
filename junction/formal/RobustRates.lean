import RobustScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}


def level (K D : R) := (K*D^2)⁻¹
theorem level_pos (kp : 0<K) (dp : 0<D) : 0<level K D :=
  inv_pos_iff.mpr (mul_pos kp (psq dp))
theorem level_eq (kp : 0<K) (dp : 0<D) : K*level K D*D^2=1 := by
  rw [show K*level K D*D^2=(K*D^2)*level K D by grind]
  exact Field.mul_inv_cancel (show K*D^2≠0 by have := mul_pos kp (psq dp);grind)

theorem level_lt (kp : 0<K) (dp : 0<D) (h : D<x) : level K x<level K D := by
  have i : 0<x := by grind
  have := mul_lt_mul_of_pos_left (sqStrict dp h) (mul_pos kp (level_pos kp i))
  apply (mul_lt_mul_iff_of_pos_left (mul_pos kp (psq dp))).mp
  have := level_eq kp i;have := level_eq kp dp; grind

theorem high_rate (kp : 0<K) (dp : 0<D) (_rp : 0<r) (h : 1<K*r*D^2) :
    level K D<r := by
  apply (mul_lt_mul_iff_of_pos_left (mul_pos kp (psq dp))).mp
  have := level_eq kp dp; grind

theorem low_rate (kp : 0<K) (dp : 0<D) (h : K*r*D^2<1) :
    r<level K D := by
  apply (mul_lt_mul_iff_of_pos_left (mul_pos kp (psq dp))).mp
  have := level_eq kp dp; grind

def Within (Z : Nat → R) (K : R) (i : Nat) (r : R) :=
  level K (Z i)<r ∧ r<level K (Z (i+1))

def Quiet (Z : Nat → R) (K : R) (k : Nat) (θ : Nat → R) (r : R) :=
  ∀ i, i<k → Within Z K i r → θ i=0

namespace Scales
variable (p : Scales k b K q N Z)
include p

theorem levelDown (i : Nat) : level K (Z i)<level K (Z (i+1)) :=
  level_lt p.kp (p.pos _) (p.drop i)

theorem ordered (l : i≤j) : level K (Z i)≤level K (Z j) := by
  induction l with
  | refl => exact le_refl _
  | @step n _ ih => exact le_trans ih (le_of_lt (p.levelDown n))

theorem edge (θ : Nat → R) (i : Nat) : Quiet Z K k θ (level K (Z i)) := by
  intro j _ h
  unfold Within at h
  by_cases u : i≤j
  · have := p.ordered u; grind
  have := p.ordered (show j+1≤i by omega); grind

theorem single (l : Within Z K i r) (j₀ : Within Z K j r) : i=j := by
  unfold Within at *
  by_cases u : i<j
  · have := p.ordered (show i+1≤j by omega); grind
  by_cases a : j<i
  · have := p.ordered (show j+1≤i by omega); grind
  omega

theorem face (h : θ i=0) (ll : level K (Z i)≤r) (uu : r≤level K (Z (i+1))) :
    Quiet Z K k θ r := by
  intro j _ w
  by_cases a : i=j
  · rw [←a,h]
  unfold Within at w
  by_cases u : i<j
  · have := p.ordered (show i+1≤j by omega); grind
  have := p.ordered (show j+1≤i by omega); grind

theorem under (l : i≤k) : level K (Z i)≤1 := by
  apply (mul_le_mul_iff_of_pos_left (mul_pos p.kp (psq (p.pos i)))).mp
  have := level_eq p.kp (p.pos i);have := p.cover l; grind

theorem sample (l : i<k) :
    ∃ r:R, 0<r ∧ Within Z K i r ∧ 4*r≤1 ∧ 4*K*r*N*(Z (i+1))^2=1 := by
  let u := Z (i+1)
  have a : 0<u := p.pos _
  have b₀ := psq a
  have j : 0<4*K*N*u^2 := mul_pos (mul_pos (by have := p.kp; grind) p.np) b₀
  obtain ⟨r,r₀,f⟩ : ∃ r:R, 0<r ∧ 4*K*N*u^2*r=1 :=
    ⟨_,inv_pos_iff.mpr j,Field.mul_inv_cancel (by grind)⟩
  have m := p.big
  have q₁ := mul_pos (mul_pos p.kp r₀) b₀
  have q₂ := mul_le_mul_of_nonneg_right m (le_of_lt q₁)
  have k₀ := mul_le_mul_of_nonneg_right m (le_of_lt (mul_pos p.np q₁))
  refine ⟨r,r₀,⟨high_rate p.kp (p.pos _) r₀ ?_, low_rate p.kp (p.pos _) ?_⟩,?_,?_⟩
  · rw [←p.ratio i];change 1<K*r*(4*N*u)^2;grind
  · change K*r*u^2<1;grind
  · have v : 1≤K*u^2 := p.cover l
    have := mul_le_mul_of_nonneg_left v (le_of_lt r₀);grind
  change 4*K*r*N*u^2=1;grind
end Scales
end Robust
