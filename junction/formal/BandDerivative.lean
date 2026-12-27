import BandPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {a b x y L K : R} {f g : R → R}

theorem slice (hc : CompleteUnit R) (p : BV 1 f) (h : Coexist.Inside 1 L)
    (hk : 0 ≤ K) (bound : ∀ x, Short.Vol.Inside 1 x → -K ≤ f x ∧ f x ≤ K)
    (l : 0 ≤ x) (j : x ≤ y) (u : x ≤ a) (v : a ≤ y) :
    -((y-x)^2*K) ≤ linearPart f a (low y L)-linearPart f a (low x L) ∧
    linearPart f a (low y L)-linearPart f a (low x L) ≤ (y-x)^2*K := by
  have hl := h.1
  have hu := h.2
  have nn := mul_nonneg (sq_nonneg (a:=y-x)) hk
  by_cases e : x ≤ L
  · have q : BV 1 (fun t => (t-a)*f t) :=
      (show BV 1 (fun t => t-a) from BV.mono (fun _ _ _ i _ => by grind)).mul p
    have z : low x L=x := by unfold low; rw [if_pos e]
    have m := lowInc j (le_refl L)
    have l1 : Coexist.Inside 1 (low x L) := by rw [z]; exact ⟨l,le_trans e hu⟩
    have l2 : Coexist.Inside 1 (low y L) := by unfold low; split <;> constructor <;> grind
    have r : low y L ≤ y := by unfold low; split <;> grind
    have d := interval (s:=-((y-x)*K)) (t:=(y-x)*K)
      (integralAt hc q l1) (integralAt hc q l2) l1.1 m (by
        intro t i k
        exact sand (show -(y-x) ≤ t-a ∧ t-a ≤ y-x by grind)
          (bound _ ⟨le_trans l1.1 i,le_trans k l2.2⟩))
    rw [affinePart hc p a l2,affinePart hc p a l1] at d
    have := mul_le_mul_of_nonneg_right (show low y L-low x L ≤ y-x by grind)
      (mul_nonneg (show 0 ≤ y-x by grind) hk)
    grind
  have b : low x L=low y L := by unfold low; split <;> split <;> grind
  rw [b]
  grind

theorem greenD (hc : CompleteUnit R) (p : BV 1 f) (h : Coexist.Inside 1 L) :
    Short.D (green f L) (tail f L) := by
  obtain ⟨F,v⟩ := p
  obtain ⟨K,k,b⟩ := v.bound
  have q : BV 1 f := ⟨_,v⟩
  apply Short.Mix.derivative
  intro x hx
  refine ⟨K,le_of_lt k,?_⟩
  intro t ht
  rw [greenExpr hc q h ht,greenExpr hc q h hx]
  unfold tail
  by_cases e : 0 ≤ t
  · have := slice hc q h (le_of_lt k) b hx (show x ≤ x+t by grind)
      (show x ≤ x+t by grind) (le_refl _)
    unfold linearPart at *
    grind
  have := slice hc q h (le_of_lt k) b ht (show x+t ≤ x by grind)
    (le_refl _) (show x+t ≤ x by grind)
  unfold linearPart at *
  grind

#print axioms greenD
end Band
