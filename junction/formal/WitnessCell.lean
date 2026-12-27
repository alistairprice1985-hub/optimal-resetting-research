import WitnessProbe
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable {Ω : Type} {u : Nat → Ω → R} {C D' : Ω → Prop} {h : Ω → R} {μ : R}

/-- Local averages on a metric graph. J averages the boundary of an
    incident star, m is the integrated triangular kernel against speed.
    Only one-sided estimates are required for the normalized integrals
    of uᵢ − s uᵢ₊₁ and μh, to arbitrary positive tolerance. -/
structure Cell (C : Ω → Prop) (u v h : Ω → R) (x : Ω) (s μ : R) : Prop where
  averages : ∀ ε, 0<ε → ∃ (J : (Ω → R) → R) (m : R), 0<m ∧
    (∀ c b, (∀ y, C y → b≤c*v y-h y) → b≤c*J v-J h) ∧
    J v + m*(u x-s*v x-ε) ≤ v x ∧
    h x ≤ J h + m*(μ*h x+ε)

structure Barrier (C D' : Ω → Prop) (u : Nat → Ω → R) (h : Ω → R)
    (s μ : R) (N : Nat) : Prop where
  speed : μ ≤ s
  start : ∀ x, C x → 0≤h x ∧ h x ≤ u 0 x
  compact : ∀ i, i≤N → ∀ c, 0<c → ∃ x, C x ∧
    ∀ y, C y → c*u (i+1) x-h x ≤ c*u (i+1) y-h y
  interior : ∀ i, i≤N → ∀ x, C x → ¬ D' x → Cell C (u i) (u (i+1)) h x s μ

theorem Cell.minimum {u v : Ω → R} {x : Ω} (a : Cell C u v h x s μ)
    (b : ∀ y, C y → c*v x-h x ≤ c*v y-h y) (p : 0<c) :
    c*(u x-s*v x) ≤ μ*h x := by
  by_cases k : c*(u x-s*v x) ≤ μ*h x
  · exact k
  let δ := c*(u x-s*v x)-μ*h x
  have d : 0<δ := by unfold δ; grind
  have l : 0<2*(c+1) := by grind
  let ε := δ*(2*(c+1))⁻¹
  have e : 0<ε := mul_pos d (inv_pos_iff.mpr l)
  have q : ε*(2*(c+1))=δ := by
    unfold ε
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  obtain ⟨J,m,f,z,r,t⟩ := a.averages ε e
  have y := z c _ b
  have w := mul_le_mul_of_nonneg_left r (le_of_lt p)
  have g : 0 < c*(u x-s*v x-ε)-(μ*h x+ε) := by unfold δ at *; grind
  have j := mul_pos f g
  grind

theorem Barrier.compare (a : Barrier C D' u h s μ N) (hs : 0<s)
    (boundary : ∀ i, i≤N → ∀ x, C x → D' x → h x ≤ (2*s)^(i+1)*u (i+1) x) :
    ∀ i, i≤N+1 → ∀ x, C x → h x ≤ (2*s)^i*u i x := by
  intro i
  induction i with
  | zero =>
    intro _ x t
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact (a.start x t).2
  | succ i ih =>
    intro l x t
    have p := Moments.power_pos (show 0<2*s by grind) (i+1)
    obtain ⟨z,k,b⟩ := a.compact i (by omega) _ p
    have m := b x t
    by_cases f : D' z
    · have := boundary i (by omega) z k f
      grind
    have q := (a.interior i (by omega) z k f).minimum b p
    have j := mul_le_mul_of_nonneg_left (ih (by omega) z k) (le_of_lt hs)
    have w := mul_le_mul_of_nonneg_right a.speed (a.start z k).1
    by_cases e : (2*s)^(i+1)*u (i+1) z<h z
    · have r := mul_pos hs (show 0<h z-(2*s)^(i+1)*u (i+1) z by grind)
      rw [Semiring.pow_succ] at q r
      grind
    grind

#print axioms Barrier.compare

end Witness
