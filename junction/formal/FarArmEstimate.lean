import FarArmChain
import FarArmCubic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
variable {m : Nat→R→R} {v₀ : R → YLow.Jet R}

theorem increases (p : Der f g) (hc : CompleteUnit R) (l : 0<a) (v : a≤b)
    (n : ∀ x,a<x → x<b → 0≤g x) : f a≤f b := by
  have :=(dScale p (-1)).decreases hc l v (by intro x i j;have :=n x i j;grind)
  grind

theorem Chain.right (hc : CompleteUnit R) (p : Chain f g F G) (i : 0<a) (j : a≤b)
    (w : f a=0) (z : g a=0) (l : F a≤0) (bound : ∀ x,a<x → x<b → G x≤6*C) :
    f b≤C*(b-a)^3 := by
  have h:=restrictD (cubic a C)
  have k:=restrictD (scale (square (shiftBy a)) (3*C))
  have d:=dScale (restrictD (shiftBy a)) (6*C)
  have :=(p.one.sub h).decreases hc i j (by
    intro x t u
    have :=(p.two.sub k).decreases hc i (le_of_lt t) (by
      intro y l₀ m
      have :=(p.three.sub d).decreases hc i (le_of_lt l₀) (by
        intro s t₀ u₀; have :=bound s t₀ (by grind);grind)
      grind)
    grind)
  grind

theorem Chain.left (hc : CompleteUnit R) (p : Chain f g F G) (i : 0<b) (j : b≤a)
    (w : f a=0) (z : g a=0) (l : F a≤0) (bound : ∀ x,b<x → x<a → -6*C≤G x) :
    f b≤C*(a-b)^3 := by
  have h:=restrictD (cubic a C)
  have k:=restrictD (scale (square (shiftBy a)) (3*C))
  have d:=dScale (restrictD (shiftBy a)) (6*C)
  have :=increases (p.one.add h) hc i j (by
    intro x t u
    have :=(p.two.add k).decreases hc (lt_trans i t) (le_of_lt u) (by
      intro y l₀ m
      have :=increases (p.three.add d) hc (by grind) (le_of_lt m) (by
        intro s t₀ u₀;have :=bound s (by grind) u₀;grind)
      grind)
    grind)
  grind
#print axioms Chain.left
#print axioms Chain.right

end FarArm

