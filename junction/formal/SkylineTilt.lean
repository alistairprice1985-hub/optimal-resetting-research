import SkylineDef
import PrismFourth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
open Bridge DiskProof
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem tilt (ht : 0<t) (q : t≤r) (ha : 0≤a) (h : a≤2) :
    ∃ j : Nat,∀ i : Nat, r^j*t^i*((i:R)-a)≤t^j*r^i*((i:R)-a) := by
  have z : ∃ j : Nat,∀ i : Nat, (i<j → (i:R)≤a) ∧ (j≤i → a≤(i:R)) := by
    by_cases x : a≤1
    · refine ⟨1,fun i => ⟨fun l => ?_,fun l => ?_⟩⟩
      · rw [show i=0 by omega,Semiring.natCast_zero]; exact ha
      obtain ⟨k,rfl⟩ : ∃ k,i=k+1 := ⟨i-1,by omega⟩
      rw [Semiring.natCast_succ]; have := Moments.cast_nn (R:=R) k; grind
    refine ⟨2,fun i => ⟨fun l => ?_,fun l => ?_⟩⟩
    · have p : i=0 ∨ i=1 := by omega
      rcases p with rfl|rfl <;> grind
    obtain ⟨k,rfl⟩ : ∃ k,i=k+2 := ⟨i-2,by omega⟩
    rw [Semiring.natCast_succ,Semiring.natCast_succ]; have := Moments.cast_nn (R:=R) k; grind
  obtain ⟨j,v⟩ := z
  refine ⟨j,fun i => ?_⟩
  have p (n : Nat) := mul_nonneg (High.pow_nn (le_of_lt ht) n)
    (High.pow_nn (le_of_lt (lt_of_lt_of_le ht q)) n)
  by_cases h : i<j
  · have w := mul_nonneg (p i) (show 0≤a-(i:R) by have := (v i).1 h; grind)
    have := mul_le_mul_of_nonneg_left (Moments.pow_le ht q (j-i)) w
    have x (s : R) : s^j=s^i*s^(j-i) := by rw [←Semiring.pow_add,show i+(j-i)=j by omega]
    rw [x r,x t]; grind
  have w := mul_nonneg (p j) (show 0≤(i:R)-a by have := (v i).2 (by omega); grind)
  have := mul_le_mul_of_nonneg_left (Moments.pow_le ht q (i-j)) w
  have x (s : R) : s^i=s^j*s^(i-j) := by rw [←Semiring.pow_add,show j+(i-j)=i by omega]
  rw [x r,x t]; grind

end Prism
