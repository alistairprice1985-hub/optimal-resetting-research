import LatticeStage
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

structure Clock (a h : R) (n : Nat) : Prop where
  npos : 0<n
  pos : 0<h
  small : h*(n:R)≤1
  eq : (1+h)*a=1-h

def diff (p : Nat → R) := fun i => p (i+1)-p i

structure Size (p : Nat → R) (m n : Nat) (γ : R) : Prop where
  pos : 0<γ
  len : m≤2*n+1
  support : stop m p
  energy : (n:R)*Lattice.energy p m ≤ γ^2
  slope : (n:R)^3*Lattice.energy (diff p) m ≤ γ^2

theorem Clock.one (h₀ : Clock a h n) : 1≤(n:R) := by
  have e := natCast_le_natCast_of_le (R:=R) _ _ h₀.npos
  rw [Semiring.natCast_one] at e;exact e

theorem Clock.positive (h₀ : Clock a h n) : 0<(n:R) := lt_of_lt_of_le zero_lt_one h₀.one

theorem Clock.scale (h₀ : Clock a h n) : 0<h*(n:R) := mul_pos h₀.pos h₀.positive

theorem Clock.range (h₀ : Clock a h n) : 0≤a ∧ a<1 ∧ h≤1-a ∧ 1-a≤2*h := by
  have u := h₀.pos
  have j := mul_le_mul_of_nonneg_left h₀.one (le_of_lt u)
  have v := h₀.small
  have w := h₀.eq
  have l : 0≤a := by
    apply (mul_le_mul_iff_of_pos_left (show 0<1+h by grind)).mp;grind
  have d := mul_nonneg (le_of_lt u) l
  have := mul_le_mul_of_nonneg_left (show a≤1 by grind) (le_of_lt u)
  grind

theorem Clock.gap (h₀ : Clock a h n) : h≤1-a^2 := by
  obtain ⟨e,b,k,_⟩ := h₀.range
  have := mul_nonneg e (show 0≤1-a by grind);grind

theorem Clock.discount (h₀ : Clock a h n) : (1-a)^2≤2*h*(1-a^2) := by
  obtain ⟨e,b,k,l⟩ := h₀.range
  have := mul_nonneg e (show 0≤1-a by grind)
  have := mul_le_mul_of_nonneg_left (show 1-a≤1-a^2 by grind)
    (le_of_lt h₀.pos)
  have := mul_le_mul_of_nonneg_left l (show 0≤1-a by grind)
  grind

theorem Size.width (g : Size p m n γ) : (m:R)≤2*(n:R)+1 := by
  have v := natCast_le_natCast_of_le (R:=R) _ _ g.len
  rw [Semiring.natCast_succ,Semiring.natCast_mul,show ((2:Nat):R)=2 by grind] at v
  exact v

end Optical.Lattice
