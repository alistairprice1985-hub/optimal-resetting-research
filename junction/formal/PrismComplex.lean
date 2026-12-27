import PrismLimit
import PrismLip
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

def sequence (α : Nat → R) (u z : C R) (j i : Nat) :=
  real (α i)*tails u z i j

theorem absolute (p : Short.Taylor.Entire α) (u z : C R) (j : Nat) :
    Absolute (sequence α u z j) := by
  let B := 1+mag u+mag z
  have a : 1+mag u≤B := by unfold B; have := magNN z; grind
  have b : mag z≤B := by unfold B; have := magNN u; grind
  obtain ⟨M,k⟩ := p.bound B (le_trans (magNN _) b)
  refine ⟨M,?_⟩
  intro n
  apply le_trans _ (k n)
  apply Count.sum_mono
  intro i _
  unfold sequence term
  rw [magMul,magReal (p.nn i)]
  exact mul_le_mul_of_nonneg_left (tailBound a b _ _) (p.nn i)

noncomputable def out (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (u : C R) (j : Nat) : Map R :=
  fun z => Classical.choose ((absolute p u z j).existsSum hc)

theorem expanded (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u z : C R) (j : Nat) :
    Summed (sequence α u z j) (out hc p u j z) :=
  Classical.choose_spec ((absolute p u z j).existsSum hc)

theorem shifted (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R) (j : Nat) :
    StepAt (out hc p u j) (out hc p u (j+1)) u := by
  apply At.all
  intro z
  apply equalSum (expanded hc p u z j) (expanded hc p u u j) (expanded hc p u z (j+1))
  intro n
  unfold sequence
  rw [tailStep u z n j]
  apply Bridge.ext <;> simp <;> grind

noncomputable def extension (hc : CompleteUnit R) (p : Short.Taylor.Entire α) : Map R :=
  out hc p (real 0) 0

theorem primary (α : Nat → R) (u z : C R) :
    sequence α u z 0=(fun i => real (α i)*pow z i) := by
  funext i
  unfold sequence
  rw [tailBase]

theorem represents (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (z : C R) :
    Summed (fun i => real (α i)*pow z i) (extension hc p z) := by
  have t := expanded hc p (real 0) z 0
  rw [primary] at t
  exact t

theorem origin (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R) :
    out hc p u 0=extension hc p := by
  funext z
  have t := expanded hc p u z 0
  rw [primary] at t
  exact uniqueSum t (represents hc p z)

theorem derivative (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R) :
    out hc p u 1 u=extension hc p.derived u := by
  have a := omitZero (expanded hc p u u 1) (by
    unfold sequence; rw [tails]; apply Bridge.ext <;> simp <;> grind)
  have h : (fun i => sequence α u u 1 (i+1)) =
      (fun i => real (Short.Taylor.delta α i)*pow u i) := by
    funext i
    unfold sequence Short.Taylor.delta
    rw [tailOne]
    apply Bridge.ext <;> simp <;> grind
  rw [h] at a
  exact uniqueSum a (represents hc p.derived u)

end Prism
