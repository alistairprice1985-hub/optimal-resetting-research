import FineFilter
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

def prodN (l : Nat → R) : Nat → R
  | 0 => 1
  | k+1 => prodN l k*l k

theorem prodN.congr {u v : Nat → R} (j : ∀ i,i<k → u i=v i) :
    prodN u k=prodN v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prodN,prodN,ih (fun i q => j i (by omega)),j k (by omega)]

def basis (τ : Nat → R) (k i : Nat) (y : R) :=
  prodN (fun j => if i=j then 1 else factor (τ j) y ^ 2) k

theorem basisNN (τ : Nat → R) (k i : Nat) (y : R) : 0≤basis τ k i y := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    unfold basis;rw [prodN]
    apply mul_nonneg ih
    split
    · exact zero_le_one
    exact sq_nonneg

theorem zeros (n : Nat) :
    mass (fun _ => (0:R)) n=0 ∧ ∀ y:R,read (fun _ => 0) n y=0 := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    constructor
    · rw [mass,show drop (fun _ => (0:R))=(fun _ => 0) from rfl,ih.1];grind
    intro y
    rw [readStep,show drop (fun _ => (0:R))=(fun _ => 0) from rfl,ih.2];grind

def unitRow (R : Type) [Field R] := put (1:R) (fun _ => 0)
theorem unitData (l : 0<n) :
    stop n (unitRow R) ∧ mass (unitRow R) n≤1 ∧ ∀ y,read (unitRow R) n y=1 := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨?_,?_,?_⟩
    · intro i h;cases i with
      | zero => omega
      | succ i => rfl
    · rw [mass,show drop (unitRow R)=(fun _ => 0) from rfl,(zeros n).1,unitRow,put];grind
    intro y;rw [readStep,show drop (unitRow R)=(fun _ => 0) from rfl,(zeros n).2,unitRow,put];grind

theorem Approx.basisRow (l : 0<n) (d : 0≤D) (s : ∀ i,i<k → Arc D (τ i)) (i : Nat) :
    Approx (basis τ k i) n (2*(k:R)*D) := by
  induction k with
  | zero =>
    obtain ⟨o,w,e⟩:=unitData (R:=R) l
    refine ⟨_,o,w,?_⟩
    intro y _
    rw [e,basis,prodN,Semiring.natCast_zero,show (1:R)-1=0 by grind,normPos (le_refl _)]
    grind
  | succ k ih =>
    have q:=ih (fun j t => s j (by omega))
    by_cases r : i=k
    · obtain ⟨p,a,h,e⟩:=q
      refine ⟨p,a,h,?_⟩
      intro y b
      have j:=e y b
      rw [show basis τ (k+1) i y=basis τ k i y by
        unfold basis;rw [prodN,if_pos r,Semiring.mul_one],Semiring.natCast_succ]
      have :=mul_nonneg d (normNN (y^n));grind
    have v:=s k (by omega)
    have j:=(q.step v).step v
    rw [show basis τ (k+1) i=(fun y => factor (τ k) y*(factor (τ k) y*basis τ k i y)) by
      funext y;unfold basis;rw [prodN,if_neg r];grind,Semiring.natCast_succ,
      show 2*((k:R)+1)*D=D+(D+2*(k:R)*D) by grind]
    exact j
#print axioms Approx.basisRow
end Fine

end Optical.Taper
