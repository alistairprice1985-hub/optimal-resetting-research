import FarArmDifferential
import ShortExtreme
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

structure Touch (f : R → R) (z d C : R) : Prop where
  value : f z=0
  width : 0<d
  cap : 0≤C
  upper : ∀ h,0<h → h<d → f (z+h)≤C*h^3 ∧ f (z-h)≤C*h^3

theorem Touch.critical (p₀ : Touch f z d C) (j : 0<z) (l : Short.D f g) : g z=0 := by
  have u:= (scale (square (shiftBy z)) C).sub l
  have w : Well (fun x=>C*(x-z)^2-f x) z:=by
    obtain ⟨r,i,k,m⟩:=smaller p₀.width zero_lt_one
    refine ⟨le_of_lt j,r,i,?_⟩
    intro x _ a b
    dsimp only
    by_cases a₀ : z=x
    · subst x;exact le_refl _
    by_cases y : z<x
    · have q:=(p₀.upper (x-z) (by grind) (by grind)).1
      rw [show z+(x-z)=x by grind] at q
      have :=mul_nonneg (mul_nonneg p₀.cap (sq_nonneg (a:=x-z))) (show 0≤1-(x-z) by grind)
      rw [p₀.value];grind
    have q:=(p₀.upper (z-x) (by grind) (by grind)).2
    rw [show z-(z-x)=x by grind] at q
    have :=mul_nonneg (mul_nonneg p₀.cap (sq_nonneg (a:=z-x))) (show 0≤1-(z-x) by grind)
    rw [p₀.value];grind
  have :=(u.well w).2 j
  grind

theorem cubic (z C : R) : Short.D (fun x=>C*(x-z)^3) (fun x=>3*C*(x-z)^2) := by
  have l:=shiftBy z
  rw [show (fun x=>C*(x-z)^3)=(fun x=>C*((x-z)^2*(x-z))) by funext;grind]
  exact (scale ((square l).mul l) C).eq (by intro x _;grind)

theorem Touch.down (p₀ : Touch f z d C) (hc : CompleteUnit R) (j : 0<z)
    (l : Short.D f g) (k : Short.D g G) : G z≤0 := by
  have a:=p₀.critical j l
  by_cases n : 0<G z
  · obtain ⟨s,t,u,v,w⟩:=k.jet z (le_of_lt j)
    obtain ⟨x,y,e⟩:=keepsign n (t:=(0:R)) (le_refl _) zero_le_one (v.add (Bdd.const (-(3*C))))
    obtain ⟨b,b₀,m,q⟩:=smaller t y
    obtain ⟨h,i,r,o⟩:=smaller b₀ p₀.width
    have f₀:=(l.sub (cubic z C)).strict hc (le_of_lt j) (show z<z+h by grind) (by
      intro p l₀ p₀
      have h₀:=mul_pos (show 0<p-z by grind) (e (p-z) (by grind) (by grind))
      have k₁:=w (p-z) (by grind) (by grind) (by grind)
      rw [show z+(p-z)=p by grind,a] at k₁
      grind (ematch := 0))
    have :=(p₀.upper h i o).1
    have :=p₀.value
    grind
  grind
#print axioms Touch.down

end FarArm

