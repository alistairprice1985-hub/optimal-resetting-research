import RegForm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem sums (hc : CompleteUnit R) (q : Reg L f)
    (l : ∀ a b u, 0 ≤ a → a ≤ b → b ≤ L → (∀ v, a ≤ v → v ≤ b → u ≤ f v) →
      (b-a)*u ≤ F b-F a) (h : Inside L x) : I f x ≤ F x-F 0 := by
  apply (q.integral hc h).2
  intro t v
  have k := h.2
  clear h
  induction v with
  | start => grind
  | @step a b s u w y z ih =>
    have := ih (le_trans y k)
    have := l a b u w.nn y k z
    grind

theorem integrate (hc : CompleteUnit R) (p : Reg L f)
    (l : ∀ a b u, 0 ≤ a → a ≤ b → b ≤ L → (∀ v, a ≤ v → v ≤ b → u ≤ f v) →
      (b-a)*u ≤ F b-F a)
    (r : ∀ a b u, 0 ≤ a → a ≤ b → b ≤ L → (∀ v, a ≤ v → v ≤ b → f v ≤ u) →
      F b-F a ≤ (b-a)*u) : Pr L F f := by
  refine ⟨p,?_⟩
  intro x hx
  have a := sums hc p l hx
  have b := sums (F:=fun t => -F t) hc (p.scale (-1)) (by
    intro i j u e h t q
    have := r i j (-u) e h t (by intro y m n; have := q y m n; grind)
    grind) hx
  rw [p.scaleI hc (-1) hx] at b
  grind

theorem Pr.compare (p : Pr L F f) (q : Pr L G g) (hc : CompleteUnit R)
    (l : 0 ≤ a) (m : a ≤ b) (t : b ≤ L)
    (v : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) :
    F b-F a ≤ G b-G a := by
  have := rise hc (q.minus p hc) l m t
    (by intro x i j; have := v x i j; grind)
  grind

#print axioms integrate

end Short.RI
