import FarArmDelta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem polyLine (a b A B : R) :
    Short.D (fun x=>Qval A B (a*x+b)) (fun x=>a*(2*(a*x+b)+A)) := by
  have d := (scale Short.D.id a).add (Short.D.const b)
  exact (((square d).add (scale d A)).add (Short.D.const B)).eq (by intro x _;grind)

theorem integralLine (e₀ : Switch.BM.Exponential E) (a b A B : R) :
    Short.D (fun x=>integral E A B (a*x+b)) (fun x=>a*weight E A B (a*x+b)) := by
  exact ((expLinear e₀ a b).mul (polyLine a b (A-2) (B-A+2))).eq
    (by intro x _;unfold weight Qval;grind)

theorem leftPr (e₀ : Switch.BM.Exponential E) (a A B : R) :
    Short.D (fun x=>integral E A B (x+a)) (fun x=>weight E A B (x+a)) := by
  have p:=integralLine e₀ 1 a A B
  simp only [Semiring.one_mul] at p
  exact p

theorem rightPr (e₀ : Switch.BM.Exponential E) (a A B : R) :
    Short.D (fun x=>integral E A B (-a-x)) (fun x=> -weight E A B (-a-x)) := by
  have p:=integralLine e₀ (-1) (-a) A B
  have q (x : R) : -1*x+ -a= -a-x:=by grind
  simp only [q] at p
  exact p.eq (by intro x _;grind)

theorem monoPr (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (f₀ : ∀ x,0≤weight E A B x) (l : x≤y) :
    integral E A B x≤integral E A B y := by
  have a:=(leftPr e₀ x A B).sub (Short.D.const (integral E A B x))
  have b:=a.rising hc (by rw [show 0+x=x by grind];grind) (by
    intro z _;have :=f₀ (z+x);grind) (by grind : 0≤y-x)
  rw [show y-x+x=y by grind] at b
  grind
#print axioms monoPr

end FarArm

