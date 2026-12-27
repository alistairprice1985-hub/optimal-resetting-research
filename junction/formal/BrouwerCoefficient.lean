import BrouwerBall
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}


/-- The truncated coefficient norm of (1-y²)U from the interpolation
construction, with X i the coefficient of y^i in U. -/
def diff (X : Nat → R) (i : Nat) := X i - if 2≤i then X (i-2) else 0

noncomputable def size (x : R) := top x (-x)
noncomputable def variation (n : Nat) (X : Nat → R) := mass n (fun i => size (diff X i))

theorem size_bounds (x : R) : 0≤size x ∧ -size x≤x ∧ x≤size x := by
  unfold size top; grind

theorem Scalar.massC {G : (Nat → R) → Nat → R}
    (h : ∀ i, i<k → Scalar n A (fun X => G X i)) :
    Scalar n A (fun X => mass k (G X)) := by
  induction k with
  | zero => exact Scalar.const _
  | succ k ih =>
    exact (ih (fun i l => h i (by omega))).add (h k (by omega))

theorem Scalar.sizeC (h : Scalar n A f) : Scalar n A (fun X => size (f X)) :=
  h.topC h.neg

theorem variation_cont (n : Nat) : Scalar n A (variation n) := by
  unfold variation
  apply Scalar.massC
  intro i l; apply Scalar.sizeC
  unfold diff
  by_cases u : 2≤i
  · simp only [if_pos u]; exact (Scalar.coord i l).sub (Scalar.coord _ (by omega))
  simp only [if_neg u]; exact (Scalar.coord i l).sub (Scalar.const _)

theorem size_scale (p : 0≤a) (x : R) : size (a*x)=a*size x := by
  by_cases k : x≤ -x
  · have := mul_le_mul_of_nonneg_left k p
    simp only [size,top,if_pos k]; grind
  have := mul_le_mul_of_nonneg_left (show -x≤x by grind) p
  simp only [size,top,if_neg k]; grind

theorem diff_scale (a : R) (X : Nat → R) (i : Nat) :
    diff (fun i => a*X i) i=a*diff X i := by
  unfold diff; split <;> grind

theorem variation_scale (n : Nat) (p : 0≤a) (X : Nat → R) :
    variation n (fun i => a*X i)=a*variation n X := by
  induction n with
  | zero => unfold variation; rw [mass,mass]; grind
  | succ n ih =>
    unfold variation at *
    rw [mass,mass,ih,diff_scale,size_scale p]
    grind

theorem variation_bound (n : Nat) (X : Nat → R) :
    0≤variation n X ∧ ∀ i, i<n → -variation n X≤X i ∧ X i≤variation n X := by
  induction n with
  | zero => exact ⟨le_refl _,by intro i l; omega⟩
  | succ n ih =>
    have q : variation (n+1) X=variation n X+size (diff X n) := rfl
    obtain ⟨u,v⟩ := ih
    obtain ⟨w,b,c⟩ := size_bounds (diff X n)
    refine ⟨by grind,?_⟩; intro i j
    by_cases t : i<n
    · have := v i t; grind
    have : i=n := by omega
    subst i
    by_cases k : 2≤n
    · have := v (n-2) (by omega)
      simp only [diff,if_pos k] at b c q
      grind
    simp only [diff,if_neg k] at b c q; grind

theorem coefficient (hc : CompleteUnit R) (p : 0<b)
    (cont : ContinuousOn n (Ball n (variation n) b) F)
    (maps : ∀ X, Ball n (variation n) b X → Ball n (variation n) b (F X)) :
    ∃ X, Ball n (variation n) b X ∧ F X=X := by
  refine ball hc p (variation_cont _) ?_ ?_ cont maps
  · intro X _ t tp _
    rw [variation_scale n tp X]; exact le_refl _
  refine ⟨b,p,?_⟩
  intro X a i j; have := a.2; have := (variation_bound n X).2 i j; grind

#print axioms coefficient
end Brouwer
