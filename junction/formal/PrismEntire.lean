import PrismComplex
import PrismBound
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
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

theorem smooth (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u v : C R) (j : Nat) :
    Smooth0 (out hc p u j) v := by
  let B := 2+mag u+mag v
  have a : 1+mag u≤B := by unfold B; have := magNN v; grind
  have b : mag v≤B := by unfold B; have := magNN u; grind
  obtain ⟨M,k⟩ := p.bound B (le_trans (magNN _) b)
  have y : 0≤M := k 0
  apply closeLip v y
  intro z l
  have t : 1+mag z≤B := by
    have e := magAdd (z-v) v
    rw [show z-v+v=z by apply Bridge.ext <;> simp <;> grind] at e
    have := magNN u
    unfold B; grind
  apply distBound (expanded hc p u z j) (expanded hc p u v j) _ (magNN _) k
  intro i
  unfold sequence term
  rw [show ∀ x y : C R,real (α i)*x-real (α i)*y=real (α i)*(x-y)
    by intros; apply Bridge.ext <;> simp <;> grind,magMul,magReal (p.nn i)]
  have := mul_le_mul_of_nonneg_left (tailsDist a t b i j) (p.nn i)
  grind

theorem regular (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R) (n j : Nat) :
    Germ n (out hc p u j) u := by
  induction n generalizing j with
  | zero => exact At.all (fun z => smooth hc p u z j)
  | succ n ih => exact ⟨_,shifted hc p u j,ih (j+1)⟩

theorem extensionGerm (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R)
    (n : Nat) : Germ n (extension hc p) u := by
  rw [←origin hc p u]
  exact regular hc p u n 0

theorem entire (hc : CompleteUnit R) (p : Short.Taylor.Entire α) :
    Bridge.Entire (extension hc p) := by
  refine ⟨extension hc p.derived,fun n z =>
    ⟨?_,extensionGerm hc p.derived z n,extensionGerm hc p z n⟩⟩
  rw [←origin hc p z]
  exact ⟨_,shifted hc p z 0,regular hc p z 3 1,derivative hc p z⟩

#print axioms entire

end Prism
