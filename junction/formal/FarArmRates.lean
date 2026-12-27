import FarArmSandwich
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Arbor Short.RI Short.Vol
variable {W₁ W₂ U₁ U₂ V₁ V₂ : Arbor.Tree R}
variable {F₁ F₂ : R → R}

def Fits (E : R→R) (p d e h : R) (Y : R→R) :=
  ∀ z,0<z → ∃ x y,UnitRelation E p d e z x ∧ UnitRelation E p d e ((1+h)*z) y ∧
    x≤Y (z^2) ∧ Y (z^2)≤y

theorem fit (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (m : Medium w₀ w₁ w₂ b c d e (1+h)) (k : 0<h)
    (q : Family c b d e (oriented b c w₀ w₁ w₂)) :
    Fits E (2*b-1) d e h (fun r=>r*q.moment 0 r) := by
  obtain ⟨l,t,j,u,v⟩:=m.lengths
  have one (L : R) : Density L (fun _=>1):=⟨regularC _,fun _ _=>le_refl _⟩
  have y : Network c b d e (unit R):=graph (one 1) l t j (one d) (one e) u v
  obtain ⟨p⟩:=y.family hc
  intro z i
  have z₀ : 0<z^2:=by have :=mul_pos i i;grind
  have x:=mul_pos (show 0<1+h by grind) i
  have w : 0<((1+h)*z)^2:=by have :=mul_pos x x;grind
  have m₁ : z^2*(1+h)≤((1+h)*z)^2:=by
    have :=mul_nonneg (mul_nonneg (le_of_lt z₀) (le_of_lt k)) (show 0≤1+h by grind)
    grind
  obtain ⟨a₁,a₂⟩:=bounds m z₀ m₁
  exact ⟨_,_,flat hc e₀ y p j i,flat hc e₀ y p j x,monotone hc p q u z₀ z₀ a₁,
    monotone hc q p u z₀ w a₂⟩
#print axioms fit

end FarArm

