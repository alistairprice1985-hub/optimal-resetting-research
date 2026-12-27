import TaperLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Correct
theorem Book.closed (hc : CompleteUnit R) {F₀ : Nat → R → R}
    (p₁ : ∀ i,Book S δ n (F₀ i) (p i)) (u : ∀ i,p i≤H) (v : Lim p A)
    (d : ∀ y,S y → Lim (fun i => F₀ i y) (f y)) : Book S δ n f A := by
  classical
  induction n generalizing F₀ f p A with
  | zero =>
    exact ⟨v.nn (fun i => (p₁ i).nn),fun y w =>
      (limitNorm (d y w)).le v (Late.all (fun i => (p₁ i).val w))⟩
  | succ n ih =>
    refine ⟨⟨v.nn (fun i => (p₁ i).nn),fun y w =>
      (limitNorm (d y w)).le v (Late.all (fun i => (p₁ i).val w))⟩,?_⟩
    intro x hx i
    let g (j : Nat) := Classical.choose ((p₁ j).2 x hx i)
    have e (j : Nat) : (∀ y,S y → F₀ j y=F₀ j x+(y-x)*g j y) ∧
      Book S δ n (g j) (p j-norm (F₀ j x)) := Classical.choose_spec ((p₁ j).2 x hx i)
    have h (j : Nat) : p j-norm (F₀ j x)≤H := by have := normNN (F₀ j x);have := u j;grind
    obtain ⟨a,σ,b,c⟩ := extract hc (le_trans (p₁ 0).nn (u 0))
      (p:=fun j => g j x) (fun j => le_trans ((e j).2.val hx) (h j))
    let V (y : R) := if y=x then a else (f y-f x)*(y-x)⁻¹
    have m (y : R) (w : S y) : Lim (fun j => g (σ j) y) (V y) := by
      by_cases k : y=x
      · subst y;rw [show V x=a by simp [V]];exact c
      have s:=((d y w).sub (d x hx)).pick b
      refine (s.mul (Lim.const ((y-x)⁻¹))).congr ?_ (by simp [V,k])
      intro j
      have := (e (σ j)).1 y w
      have := Field.mul_inv_cancel (show y-x≠0 by grind)
      grind
    exact ⟨V,fun y w => limitEq ((d y w).pick b)
      (((d x hx).pick b).add ((Lim.const (y-x)).mul (m y w))) (fun j => (e (σ j)).1 y w),
      ih (fun j => (e (σ j)).2) (fun j => h (σ j)) ((v.sub (limitNorm (d x hx))).pick b) m⟩

#print axioms Book.closed

end Optical.Taper
