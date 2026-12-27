import CrRegular
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}
variable {T : Type}

/-- Positive integration on a unital algebra, with a specified support.
One may use all continuous real functions on a compact sample space. -/
structure Law (T R : Type) [Field R] [LE R] (support : T → Prop) where
  ok : (T → R) → Prop
  I : (T → R) → R
  constant : ∀ c, ok (fun _ => c)
  add : ∀ f g, ok f → ok g → ok (fun t => f t+g t)
  mul : ∀ f g, ok f → ok g → ok (fun t => f t*g t)
  value : ∀ c, I (fun _ => c) = c
  sum : ∀ f g, ok f → ok g → I (fun t => f t + g t) = I f + I g
  factor : ∀ c f, ok f → I (fun t => c * f t) = c * I f
  mono : ∀ f g, ok f → ok g → (∀ t, support t → f t ≤ g t) → I f ≤ I g

namespace Law
variable {P : T → Prop} (l : Law T R P) {f g : T → R} {a b : R}

theorem bounds (hf : l.ok f) (h : ∀ t, P t → a ≤ f t ∧ f t ≤ b) : a ≤ l.I f ∧ l.I f ≤ b := by
  have i := l.mono _ _ (l.constant a) hf (fun t ht => (h t ht).1)
  have j := l.mono _ _ hf (l.constant b) (fun t ht => (h t ht).2)
  rw [l.value] at i j
  exact ⟨i,j⟩

theorem difference (hf : l.ok f) (hg : l.ok g)
    (h : ∀ t, P t → -a ≤ g t-f t ∧ g t-f t ≤ a) :
    -a ≤ l.I g-l.I f ∧ l.I g-l.I f ≤ a := by
  have i := l.mono _ _ hf (l.add _ _ hg (l.constant a))
    (fun t ht => by have := (h t ht).1; grind)
  have j := l.mono _ _ hg (l.add _ _ hf (l.constant a))
    (fun t ht => by have := (h t ht).2; grind)
  rw [l.sum _ _ hg (l.constant a),l.value] at i
  rw [l.sum _ _ hf (l.constant a),l.value] at j
  grind

theorem quadratic (hf : l.ok f) (a b c : R) :
    l.I (fun t => a+b*f t+c*(f t*f t)) = a+b*l.I f+c*l.I (fun t => f t*f t) := by
  have h := l.mul _ _ hf hf
  have x := l.mul _ _ (l.constant b) hf
  have y := l.mul _ _ (l.constant c) h
  rw [l.sum _ _ (l.add _ _ (l.constant a) x) y,l.sum _ _ (l.constant a) x,
    l.value,l.factor _ _ hf,l.factor _ _ h]

theorem moments {S : R → Prop} (X : T → R) (Z : R → R)
    (hf : l.ok (fun t => Z (X t))) (hs : ∀ t, P t → S (X t)) :
    MomentsOn S Z (l.I (fun t => Z (X t))) (l.I (fun t => Z (X t)*Z (X t))) := by
  intro a b c h
  have k := l.mul _ _ hf hf
  have x := l.mul _ _ (l.constant b) hf
  have y := l.mul _ _ (l.constant c) k
  rw [←l.quadratic hf a b c,←l.value 0]
  apply l.mono _ _ (l.add _ _ (l.add _ _ (l.constant a) x) y) (l.constant 0)
  intro t ht
  have i := h (X t) (hs t ht)
  rwa [Semiring.pow_two] at i

end Law

noncomputable def low (x y : R) := by classical exact if x ≤ y then x else y

theorem low_spec {x y a b : R} (h : 0 ≤ x) (g : 0 ≤ y) (l : a ≤ y) (u : y ≤ b) :
    MinAvg a b x (low x y) := by
  unfold low
  split <;> constructor <;> grind

theorem low_move {x y z t d : R} (l : x-d ≤ z) (u : z ≤ x+d) (k : y-d ≤ t) (w : t ≤ y+d) :
    -d ≤ low z t - low x y ∧ low z t - low x y ≤ d := by
  unfold low
  split <;> split <;> grind

theorem minAvg {P : T → Prop} (l : Law T R P) (X : T → R) {a b x : R}
    (h : 0 ≤ x) (hx : ∀ t, P t → 0 ≤ X t ∧ a ≤ X t ∧ X t ≤ b)
    (hk : l.ok (fun t => low x (X t))) : MinAvg a b x (l.I (fun t => low x (X t))) := by
  have i (t : T) (v : P t) : MinAvg a b x (low x (X t)) :=
    low_spec h (hx t v).1 (hx t v).2.1 (hx t v).2.2
  have j := l.bounds hk (a:=0) (b:=x) (fun t v => ⟨(i t v).nonnegative,(i t v).leLeft⟩)
  have k := l.bounds hk (a:=0) (b:=b) (fun t v => ⟨(i t v).nonnegative,(i t v).leRight⟩)
  exact ⟨j.1,j.2,k.2,fun r => (l.bounds hk (a:=a) (b:=b)
    (fun t v => ⟨(i t v).lower r,(i t v).leRight⟩)).1⟩

theorem upper_product {x y a b : R} (l : 0 ≤ x) (v : 0 ≤ y) (u : x ≤ a) (w : y ≤ b) :
    x*y ≤ a*b := le_trans (mul_le_mul_of_nonneg_right u v)
      (mul_le_mul_of_nonneg_left w (le_trans l u))

theorem change_product {x y a b : R} (l : 0 ≤ x) (u : x ≤ a) (v : -b ≤ y) (w : y ≤ b) :
    -(a*b) ≤ x*y ∧ x*y ≤ a*b := by
  have := mul_le_mul_of_nonneg_left v l
  have := mul_le_mul_of_nonneg_left w l
  have := mul_le_mul_of_nonneg_right u (show 0 ≤ b by grind)
  grind
end Cr
