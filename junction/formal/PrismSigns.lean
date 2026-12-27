import PrismSignCount
import PrismSignColor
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
variable [Euclidean R] {δ : R} {β ν : Nat → R} {m : Nat} {B₀ : Map R}

theorem signs (hc : CompleteUnit R) (h : 0<δ) (p : ∀ z,mag z≤288*δ → ∀ j,Germ j B₀ z)
    (realAxis : ∀ x,0≤x → x≤64*δ → (B₀ (real (-x))).im=0)
    (v : ∀ i,i<n → 0<ν i ∧ ν i≤64*δ) (o : ∀ i j,i<j → j<n → ν i≤ν j)
    (l : B₀ (real (32*δ))=real b) (w : 0<b)
    (size : ∀ z,mag z≤288*δ → mag (B₀ z)≤2^N*b) :
    ∃ (m : Nat) (β : Nat → R), m≤N ∧ (∀ i j,i<j → j<m → β i<β j) ∧
      (∀ i,i<m → 0<β i ∧ β i≤64*δ ∧ B₀ (real (-(β i)))=real 0) ∧
      ((∀ i,i<n → 0≤Tower.product β δ m (-(ν i))*(B₀ (real (-(ν i)))).re) ∨
       (∀ i,i<n → Tower.product β δ m (-(ν i))*(B₀ (real (-(ν i)))).re≤0)) := by
  obtain ⟨m,β,a,u,c⟩ := scalarSigns hc h (keepsAxis p) v o
  have r (i : Nat) (hi : i<m) : 0<β i ∧ β i≤64*δ ∧ B₀ (real (-(β i)))=real 0 := by
    obtain ⟨i₁,i₂,i₃⟩ := u i hi
    exact ⟨i₁,i₂,Bridge.ext i₃ (realAxis _ (le_of_lt i₁) i₂)⟩
  refine ⟨m,β,?_,a,r,c⟩
  have eq : sq B₀ (32*δ) 0=b^2 := by
    change (B₀ (real (32*δ))).re^2 + (B₀ (real (32*δ))).im^2=b^2
    rw [←magSq,l,magReal (le_of_lt w)]
  apply zeroBudget h hc (fun i hi => ⟨(r i hi).1,(r i hi).2.1⟩) (discData h p a r)
  · rw [eq]; have := mul_pos w w; grind
  intro x y t
  rw [eq,show sq B₀ x y=(mag (B₀ ⟨x,y⟩))^2 from (magSq _).symm]
  have z := DiskProof.powWeak (magNN _) (size _ (within h (by rw [t]; exact le_refl _))) 2
  rw [Moments.pow_mul_base, Moments.pow_mul_exp, Nat.mul_comm, ←Moments.pow_mul_exp,
    show (2:R)^2=4 by grind] at z
  exact z

#print axioms signs

end Prism
