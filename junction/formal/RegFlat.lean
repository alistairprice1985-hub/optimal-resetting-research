import RegShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Pr.flat (p : Pr L F f) (hc : CompleteUnit R) (ha : 0 ≤ a) (ab : a ≤ b)
    (hb : b ≤ L) (q : ∀ t, a < t → t < b → f t=0) : F a=F b := by
  obtain ⟨K,h,z⟩ := p.ok.bound
  have u (i j : R) (e : 0 ≤ i) (m : i ≤ j) (l : j ≤ L) :=
    p.increment hc e m l (fun t s d => z t ⟨le_trans e s,le_trans d l⟩)
  have t (e : R) (he : 0 < e) :
      F a ≤ F b+e*(2*K) ∧ F b ≤ F a+e*(2*K) := by
    by_cases k : a+e ≤ b-e
    · have i := u a (a+e) ha (by grind) (by grind)
      have j := u (b-e) b (by grind) (by grind) hb
      have v := p.increment hc (a:=a+e) (b:=b-e) (x:=0) (y:=0)
        (by grind) k (by grind) (by
          intro s l m; rw [q s (by grind) (by grind)]; exact ⟨le_refl _,le_refl _⟩)
      grind
    have := u a b ha ab hb
    have := mul_le_mul_of_nonneg_right (show b-a ≤ 2*e by grind) (le_of_lt h)
    grind
  have j : 0 < 2*K := by grind
  exact le_antisymm (tight j (fun _ he => (t _ he).1)) (tight j (fun _ he => (t _ he).2))

theorem Pr.delta (p : Pr L F f) (u : Pr L G g) (hc : CompleteUnit R)
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (q : ∀ t, a < t → t < b → f t=g t) : F b-F a=G b-G a := by
  have h := (p.minus u hc).flat hc ha ab hb
    (by intro t l r; rw [q t l r]; grind)
  grind

open Classical in
noncomputable def stepAt (a t : R) := if a < t then (1:R) else 0

theorem stepBV (L a : R) : BV L (stepAt a) := by
  apply BV.mono
  intro x y _ m _
  unfold stepAt
  split <;> split <;> grind

theorem stepI (hc : CompleteUnit R) (p : Reg L f) (h : Inside L a) :
    I (wt (stepAt a) f) L=I f L-I f a := by
  have d := (ofBV (stepBV L a)).mul p
  have e := Pr.primitive d hc
  have l := e.flat hc (le_refl _) h.1 h.2 (by
    intro t _ k
    unfold wt stepAt
    split <;> grind)
  have v := e.delta (Pr.primitive p hc) hc h.1 h.2 (le_refl _) (by
    intro t x _
    unfold wt stepAt
    split <;> grind)
  rw [d.zero hc (le_trans h.1 h.2)] at l
  grind

#print axioms stepI

end Short.RI
