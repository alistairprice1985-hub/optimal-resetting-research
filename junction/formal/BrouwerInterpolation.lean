import BrouwerCoefficient
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}


theorem size_sum (x y : R) : size (-(x+y))≤size x+size y := by
  have h : -(x+y)≤size x+size y := by
    have := (size_bounds x).2.1; have := (size_bounds y).2.1; grind
  have t : x+y≤size x+size y := by
    have := (size_bounds x).2.2; have := (size_bounds y).2.2; grind
  change top (-(x+y)) (- -(x+y))≤size x+size y
  unfold top
  split <;> grind

theorem diff_congr (h : ∀ j, j<n → Z j= -(X j+Y j)) (l : i<n) :
    diff Z i= -(diff X i+diff Y i) := by
  unfold diff; rw [h i l]
  by_cases j : 2≤i
  · simp only [if_pos j,h (i-2) (by omega)]; grind
  simp only [if_neg j]; grind

theorem variation_sum (h : ∀ i, i<n → Z i= -(X i+Y i)) :
    variation n Z≤variation n X+variation n Y := by
  induction n with
  | zero => unfold variation; simp only [mass]; grind
  | succ n ih =>
    have q := ih (fun i j => h i (by omega))
    have u := size_sum (diff X n) (diff Y n)
    rw [←diff_congr h (show n<n+1 by omega)] at u
    change variation n Z + size (diff Z n) ≤
      variation n X + size (diff X n) + (variation n Y + size (diff Y n))
    grind

def evaluate (n : Nat) (X : Nat → R) (s : R) := mass n (fun i => X i*s^i)

theorem evaluate_cancel (h : ∀ i, i<n → Z i= -(X i+Y i)) (s : R) :
    evaluate n Z s= -(evaluate n X s+evaluate n Y s) := by
  induction n with
  | zero => unfold evaluate; simp only [mass]; grind
  | succ n ih =>
    have q := ih (fun i j => h i (by omega))
    change evaluate n Z s + Z n*s^n = -(evaluate n X s + X n*s^n +
      (evaluate n Y s + Y n*s^n))
    rw [h n (by omega),q]; grind

/-- Exact cancellation for two parameter-dependent interpolation
polynomials. The two estimates can be supplied independently and no
hypothesis is imposed on the tails of F and G past degree n-1. -/
theorem interpolation (hc : CompleteUnit R) (p : 0<b)
    (cf : ContinuousOn n (Ball n (variation n) b) F)
    (cg : ContinuousOn n (Ball n (variation n) b) G)
    (bd : ∀ X, Ball n (variation n) b X → variation n (F X)+variation n (G X)≤b) :
    ∃ X, Ball n (variation n) b X ∧ (∀ i, i<n → X i= -(F X i+G X i)) ∧
      ∀ s g h : R, evaluate n X s+g+h =
        (g-evaluate n (F X) s)+(h-evaluate n (G X) s) := by
  let H := fun X : Nat → R => fun i => if i<n then -(F X i+G X i) else 0
  have ct : ContinuousOn n (Ball n (variation n) b) H := by
    apply ContinuousOn.of_coord
    intro i j
    simp only [H,if_pos j]; exact ((cf.coord i j).add (cg.coord i j)).neg
  have c (X) (i) (l : i<n) : H X i= -(F X i+G X i) := if_pos l
  obtain ⟨X,q,u⟩ := coefficient hc p ct (by
    intro X h
    exact ⟨by intro i l; simp [H,show ¬i<n by omega],
      le_trans (variation_sum (c X)) (bd _ h)⟩)
  have w := c X
  rw [u] at w
  refine ⟨X,q,w,?_⟩
  intro s g h; rw [evaluate_cancel w s]; grind (ematch := 0)

#print axioms interpolation
end Brouwer
