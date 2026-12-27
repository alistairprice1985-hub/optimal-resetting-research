import SwitchCube
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}

def reset (X : Nat → R) (i : Nat) (x : R) := fun j => if j=i then x else X j

theorem Cube.resetAt (h : Cube X) (i : Nat) (l : 0≤x) (u : x≤1) : Cube (reset X i x) := by
  intro j; unfold reset; split
  · exact ⟨l,u⟩
  exact h j

def Apart (i : Nat) (X Y : Nat → R) (r : R) :=
  ∀ j, j≠i → -r ≤ X j-Y j ∧ X j-Y j ≤ r

def Balanced (i : Nat) (F : (Nat → R) → R) (s : R) :=
  0<s ∧ (∀ X, Cube X → X i=0 → F X≤0) ∧ (∀ X, Cube X → X i=1 → 0≤F X) ∧
  ∀ X Y, Cube X → Cube Y → Y i≤X i → ∀ r, 0≤r → Apart i X Y r →
    s*(4*(X i-Y i)-r) ≤ 1000*(F X-F Y) ∧ (r=0 → F X-F Y ≤ 4*s*(X i-Y i))

variable {F : (Nat → R) → R}

theorem response (hc : CompleteUnit R) (h : Balanced i F s) (u : Cube X) :
    ∃ x, 0≤x ∧ x≤1 ∧ F (reset X i x)=0 := by
  refine scalarRoot hc (fun x => F (reset X i x))
    (h.2.1 _ (u.resetAt _ (le_refl _) zero_le_one) (by simp [reset]))
    (h.2.2.1 _ (u.resetAt _ zero_le_one (le_refl _)) (by simp [reset]))
    (show 0<4*s by have := h.1; grind) ?_
  intro x y l j v
  have e := (h.2.2.2 _ _ (u.resetAt i (le_trans l j) v) (u.resetAt i l (le_trans j v))
    (by simp [reset,j]) 0 (le_refl _) (by intro k ne; simp only [reset,if_neg ne]; grind)).2 rfl
  simpa only [reset,if_true] using e

theorem shrink (h : Balanced i F s) (u : Cube X) (v : Cube Y)
    (xl : 0≤x) (xu : x≤1) (yl : 0≤y) (yu : y≤1)
    (xe : F (reset X i x)=0) (ye : F (reset Y i y)=0)
    (rp : 0≤r) (near : Close X Y r) : 2*(x-y)≤r := by
  by_cases k : y≤x
  · have w := (h.2.2.2 _ _ (u.resetAt i xl xu) (v.resetAt i yl yu) (by simp [reset,k]) r rp
      (by intro j ne; simp only [reset,if_neg ne]; exact near j)).1
    rw [xe,ye] at w
    have a : 4*(x-y)-r ≤ 0 := by
      apply (mul_le_mul_iff_of_pos_left h.1).mp
      simp only [reset,if_true] at w; grind
    grind
  grind

theorem matchAll (hc : CompleteUnit R) (js : List Nat) (f : Nat → (Nat → R) → R)
    (u : ∀ i∈js, ∃ s, Balanced i (f i) s) :
    ∃ X, Cube X ∧ ∀ i∈js, f i X=0 := by
  classical
  let Sol := fun X i x => 0≤x ∧ x≤(1:R) ∧ (i∈js → Cube X → f i (reset X i x)=0) ∧
    (i∉js → x=0)
  have ex (X : Nat → R) (i : Nat) : ∃ x, Sol X i x := by
    by_cases j : i∈js ∧ Cube X
    · obtain ⟨_,w⟩ := u _ j.1
      obtain ⟨x,l,r,k⟩ := response hc w j.2
      exact ⟨x,l,r,fun _ _ => k,fun v => False.elim (v j.1)⟩
    exact ⟨0,le_refl _,zero_le_one,fun a b => False.elim (j ⟨a,b⟩),fun _ => rfl⟩
  let G := fun X i => Classical.choose (ex X i)
  have sp (X i) : Sol X i (G X i) := Classical.choose_spec (ex X i)
  have maps (X : Nat → R) (_ : Cube X) : Cube (G X) :=
    fun i => ⟨(sp X i).1,(sp X i).2.1⟩
  obtain ⟨X,a,b⟩ := contraction hc G maps (by
    intro X Y p q r l z i
    obtain ⟨xl,xu,xg,x0⟩ := sp X i
    obtain ⟨yl,yu,yg,y0⟩ := sp Y i
    by_cases j : i∈js
    · obtain ⟨_,w⟩ := u _ j
      exact shrink w p q xl xu yl yu (xg j p) (yg j q) l z
    rw [x0 j,y0 j]; grind)
  refine ⟨X,a,?_⟩
  intro i j
  have w := (sp X i).2.2.1 j a
  rw [b,show reset X i (X i)=X by funext k; unfold reset; split <;> grind] at w
  exact w

#print axioms matchAll
end Switch.Design
