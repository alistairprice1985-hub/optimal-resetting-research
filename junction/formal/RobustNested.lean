import RobustTune
import JunctionLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}

open Arbor Prism.JunctionLink

/-- The two actual reflecting segments have identical density profiles
    restricted to their prescribed lengths. The path has unit speed. -/
def Physical (hc : CompleteUnit R) (b c X Y K : R) (w f : R → R) :=
  ∃ g : Medium (fun _ => 1) w w b c X Y K, Result g hc f

/-- Exact count-direction inequality from the layer argument. Each selected
    minimizer is positive and every separating barrier is strict. -/
theorem nested (hc : CompleteUnit R) (bp : 0<b) (sm : 2*b≤1) (unit : b+c=1)
    (left : 2*b≤X) (right : 2*b≤Y) (kp : 1≤K) (l : 1≤k) (v : 2≤q)
    (budget : (4096*q)^(2*k)≤K*b^2) :
    ∃ Z θ f, Scales k b K q (1024*q) Z ∧ Brouwer.Box k θ ∧
      Physical hc b c X Y K (stack Z (1024*q) K k θ) f ∧ Ridge k q f := by
  obtain ⟨Z,p⟩ := scales l bp sm kp v budget
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := route hc bp (show b≤c by grind) unit
  obtain ⟨θ,f,a,j,h⟩ := p.tuneStack d left right
  have i := p.segment hc (show 0<X by grind) a
  have u := p.segment hc (show 0<Y by grind) a
  have m : Medium (fun _ => 1) (stack Z (1024*q) K k θ) (stack Z (1024*q) K k θ)
      b c X Y K :=
    ⟨⟨unitDensity,i.speed,u.speed⟩,⟨fun _ _ => kp,i.upper,u.upper⟩,
      le_of_lt bp,d.last,unit,le_of_lt i.len,le_of_lt u.len⟩
  exact ⟨Z,θ,f,p,a,⟨m,ofSpatial hc m h⟩,j⟩

def Selected (k : Nat) (q : R) (f : R → R) :=
  ∃ s : Nat → R, (∀ i, i<k → Global f (s i)) ∧
    ∀ i j, i<j → j<k → s i<s j ∧
      ∃ x, s i<x ∧ x<s j ∧ q*f (s i)<f x

theorem Ridge.selected (h : Ridge k q f) : Selected k q f := by
  obtain ⟨s,i,j⟩ := h
  exact ⟨s,fun l m => ⟨le_of_lt (i l m).1,(i l m).2⟩,j⟩

theorem single (hc : CompleteUnit R) (bp : 0≤b) (cp : 0<c) (unit : b+c=1)
    (left : 0≤X) (right : 0≤Y) (kp : 1≤K) (q : R) :
    ∃ f, Physical hc b c X Y K (fun _ => 1) f ∧ Selected 1 q f := by
  have flat (L:R) : Density L (fun _ => 1) := ⟨regularC _,fun _ _ => le_refl _⟩
  have m : Medium (fun _ => 1) (fun _ => 1) (fun _ => 1) b c X Y K :=
    ⟨⟨flat _,flat _,flat _⟩,⟨fun _ _ => kp,fun _ _ => kp,fun _ _ => kp⟩,
      bp,cp,unit,left,right⟩
  obtain ⟨f,d⟩ := complete hc m
  obtain ⟨x,j⟩ := d.attained
  exact ⟨f,⟨m,d⟩,fun _ => x,fun _ _ => j,fun _ _ i l => False.elim (by omega)⟩

#print axioms nested
#print axioms single
end Robust
