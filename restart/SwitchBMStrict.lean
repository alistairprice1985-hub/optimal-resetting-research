import SwitchBMAvoid
import SwitchBMFlat
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {cs : List R}

/-- The smooth gap equals score loss from the maximum times the positive
    denominator. Its second derivative tests nondegeneracy at the optimum. -/
def deficit (E : R → R) (μ : List (R×R)) (c t : R) :=
  gap (miss E μ) (score E μ c t) (score E μ c t*c+1)

theorem strict (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (pos : ∀ a∈cs,0<a) (r : Realizes (loss E μ) cs) (k : μ.length=cs.length+1)
    (cp : 0<c) (w : Min (loss E μ) c t) :
    0<der (der (deficit E μ c t)) t := by
  have l := winnerPos e m cp w
  have n := missNice e m.valid
  let q := score E μ c t
  obtain ⟨h,u⟩ := contact e m cp w (q:=q) rfl
  have z : der (gap (miss E μ) q (q*c+1)) t=0 := by
    have a := n.first q (q*c+1) t
    have v : miss E μ t≠0 := by have := missPos e m l; grind
    unfold wr at a; rw [h,u] at a; grind
  have p : ∀ x,0<x → 0≤gap (miss E μ) q (q*c+1) x := by
    intro x xp
    rw [support e m cp xp]
    have y := w.best x (le_of_lt xp)
    unfold loss at y
    exact mul_nonneg (by unfold q; grind) (le_of_lt (mul_pos (scalePos cp x) (missPos e m xp)))
  have a := secondAt hc (n.gapN _ _) l h z p
  change 0<der (der (gap (miss E μ) q (q*c+1))) t
  by_cases f : der (der (gap (miss E μ) q (q*c+1))) t=0
  · have y := flatTransfer n l h z f (a.2 f)
    rw [peakMiss e m.valid] at y
    exact False.elim (noDouble hc e m pos r k cp w y.1 y.2)
  have := a.1; grind

theorem strictRate (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (pos : ∀ a∈cs,0<a) (r : RateList E μ cs) (k : μ.length=cs.length+1)
    (cp : 0<c) (w : WinsAt E μ c t) :
    let s := sqrtRate hc t
    0<der (der (deficit E μ c s)) s := by
  have h := sqrtSpec hc ((paidOptimal hc e m cp).mp w).1
  apply strict hc e m pos ((rateEquiv hc e m).mp r) k cp
  apply (win e m cp h.1).mp
  rw [h.2]; exact w

#print axioms strictRate
end Switch.BM
