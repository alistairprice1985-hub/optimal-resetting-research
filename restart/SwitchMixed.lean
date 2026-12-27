import SwitchExpansion
import SwitchTangent
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}

variable {w : Law R}

def mixQ (κ : R) (as : List R) (w : Law R) : FieldFn R :=
  fun t X r => combine (full κ as) (w X) (Q t r)

theorem expMix (κ : R) (v : Pos as) (h : Smooth w) :
    Expansion as (mixQ κ as w) ∧ Expansion as (fun t X r => r*mixQ κ as w t X r) := by
  induction as generalizing w with
  | nil =>
    have z (t : R) (X : Nat → R) (r : R) : mixQ κ [] w t X r=0 := by
      unfold mixQ
      apply vanish; intro i _
      simp only [full,List.nil_append,List.drop_eq_nil_of_le (show [κ].length≤i+1 by simp),Q]
      grind
    constructor <;> apply (Expansion.fixed (0:R)).change <;> intros <;> dsimp only <;> rw [z] <;> grind
  | cons a as ih =>
    have ap := v a (by simp)
    have t : Pos as := fun _ m => v _ (by simp [m])
    have b := ((expQ κ t).1.scale (f:=fun X _ => w X 0) (h 0)).add
      (ih (w:=fun X i => w X (i+1)) t (fun i => h (i+1))).1
    have a0 : Expansion as (mixQ κ (a::as) w) := by
      apply b.change
      intro s X r _; unfold mixQ; rw [fullStep,combineStep]
    exact ⟨a0.grow ap,a0.growR ap⟩

def blend (p : Nat → R) (w : Law R) (t : R) (X : Nat → R) (i : Nat) := p i+t*w X i

theorem positive (v : Positive as p) (h : Smooth w)
    (m : ∀ X, total (ks as.length) (w X)=0) :
    Eventually (fun t => ∀ X, Cube X → Positive as (blend p w t X)) := by
  have e (i : Nat) (l : i∈ks as.length) : Eventually (fun t => ∀ X, Cube X → 0<blend p w t X i) := by
    have a := v.1 i (mem.mp l)
    obtain ⟨d,k,u⟩ := Fixed.tiny 2 a
    apply ((h i).tiny k).map
    intro t _ z X q
    have := z.value X q 0 (le_refl _)
    unfold Box at this; unfold blend; grind
  apply (Eventually.forallList _ (p:=fun i t => ∀ X, Cube X → 0<blend p w t X i) e).map
  intro t _ z X q
  refine ⟨fun i l => z i (mem.mpr l) X q,?_⟩
  unfold blend; rw [plus,FirstStep.scale,v.2,m]; grind

theorem blendEq (κ : R) (as : List R) (p : Nat → R) (w : Law R) (t : R) (X : Nat → R) (r : R) :
    combine (full κ as) (blend p w t X) (Q t r)=
      mixQ κ as (fun _ => p) t X r+t*mixQ κ as w t X r := by
  unfold blend mixQ; rw [combineAdd,combineScale]

#print axioms expMix
#print axioms positive
end Path
end Switch.Design
