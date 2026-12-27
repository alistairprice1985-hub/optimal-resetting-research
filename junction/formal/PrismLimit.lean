import PrismCalc
import BridgeSeries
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

theorem magTiny (p : mag z₀≤0) : z₀=real 0 := by
  have := coordinates z₀
  apply Bridge.ext <;> simp <;> grind

theorem isolate {x y z a b d c : C R} (h : mag (a-b-c*d)≤B)
    (p : mag (x-a)<s) (q : mag (y-b)<s) (v : mag (z-d)<s) :
    mag (x-y-c*z)≤B+(2+mag c)*s := by
  have e : x-y-c*z=((a-b-c*d)+(x-a))-(y-b)-c*(z-d) := by
    apply Bridge.ext <;> simp <;> grind
  rw [e]
  have l := magSub ((a-b-c*d)+(x-a)-(y-b)) (c*(z-d))
  rw [magMul] at l
  have := magAdd (a-b-c*d) (x-a)
  have := magSub ((a-b-c*d)+(x-a)) (y-b)
  have := mul_le_mul_of_nonneg_left (le_of_lt v) (magNN c)
  grind

theorem pass (p : Summed ξ z₀) (q : Summed η z₁) (u : Summed ζ z₂)
    (v : ∀ n,mag (total ξ n-total η n-z₃*total ζ n)≤B) :
    mag (z₀-z₁-z₃*z₂)≤B := by
  apply tight (show 0<2+mag z₃ by have := magNN z₃; grind)
  intro s hs
  obtain ⟨i,a⟩ := p s hs
  obtain ⟨j,b⟩ := q s hs
  obtain ⟨k,c⟩ := u s hs
  let n := i+j+k
  have g := isolate (v n) (a n (by unfold n; omega)) (b n (by unfold n; omega))
    (c n (by unfold n; omega))
  grind

theorem equalSum (p : Summed ξ z₀) (q : Summed η z₁) (u : Summed ζ z₂)
    (v : ∀ n,ξ n=η n+z₃*ζ n) : z₀=z₁+z₃*z₂ := by
  have h (n : Nat) : total ξ n=total η n+z₃*total ζ n := by
    induction n with
    | zero => simp only [total]; apply Bridge.ext <;> simp <;> grind
    | succ n ih =>
      rw [total,ih,total,total,v n]
      apply Bridge.ext <;> simp <;> grind
  have s := magTiny (pass (z₃:=z₃) p q u (B:=0) (by
    intro n
    rw [h n,show ∀ x y : C R,x+y-x-y=real 0 by
      intro x y; apply Bridge.ext <;> simp <;> grind,magReal (le_refl _)]
    exact le_refl _))
  have := congrArg C.re s
  have := congrArg C.im s
  rw [show z₀=(z₀-z₁-z₃*z₂)+(z₁+z₃*z₂) by apply Bridge.ext <;> simp <;> grind,s]
  apply Bridge.ext <;> simp <;> grind

theorem uniqueSum (p : Summed ξ z₀) (q : Summed ξ z₁) : z₀=z₁ := by
  have v : z₀=z₁+real 0*z₁ := equalSum p q q (by
    intro n; apply Bridge.ext <;> simp <;> grind)
  rw [v]; apply Bridge.ext <;> simp <;> grind

theorem omitZero (p : Summed ξ z₀) (h : ξ 0=real 0) :
    Summed (fun i => ξ (i+1)) z₀ := by
  have e (n : Nat) : total (fun i => ξ (i+1)) n=total ξ (n+1) := by
    induction n with
    | zero => simp only [total,h]; apply Bridge.ext <;> simp <;> grind
    | succ n ih =>
      rw [total,ih]; rfl
  intro b l
  obtain ⟨n,j⟩ := p b l
  exact ⟨n,fun m i => by rw [e]; exact j _ (by omega)⟩

end Prism
