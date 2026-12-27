import FarArmChain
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

theorem Chain.critical {h₀ h₁ h₂ H₀ H₁ H₂ : R→R}
    (p : Chain f g F G) (l : Der h₀ h₁) (k : Der h₁ h₂)
    (u : Der H₀ H₁) (v : Der H₁ H₂) (i : 0<a)
    (z : ∀ s,0<s → f s=h₀ s*H₀ s)
    (nn : 0≤H₀ a) (h : h₀ a=0) (j : h₁ a=0) (t : h₂ a≤0) :
    f a=0 ∧ g a=0 ∧ F a≤0 := by
  have y (s : R) (b : 0<s):=p.one.unique (l.mul u) z b
  have w:=p.two.unique ((k.mul u).add (l.mul v)) (fun s b=>y s b) i
  have q:=mul_le_mul_of_nonneg_right t nn
  have :=y a i
  rw [z _ i,h]
  rw [h,j] at w this
  grind

theorem contact (p : Ladder m 3) (d : Short.Curve v₀) (i : 0<a)
    (e : ∀ x,0<x → (v₀ x).v*hit m 0 x=m 0 x)
    (n : 0≤hit m 0 a) (w : (v₀ a).d=0) (z : (v₀ a).dd≤0) :
    residual m a 0 a=0 ∧ -residual m a 1 a=0 ∧ 2*residual m a 2 a≤0 := by
  have x : Der (fun r=>(v₀ r).v-(v₀ a).v) (fun r=>(v₀ r).d) :=
    ((restrictD d.diff).sub (Der.const _)).eq (by intro r;grind)
  have t:=derivs (ladderHit p)
  have y:=mul_nonneg (le_of_lt i) n
  refine (derivs (residualLadder p a)).critical x (restrictD d.twice)
    (dScale t.one (a*hit m 0 a)) (dScale t.two (a*hit m 0 a)) i ?_
    (mul_nonneg y n) (by grind) w z
  intro s j
  unfold residual
  rw [←e a i,←e s j]
  grind
#print axioms contact

end FarArm

