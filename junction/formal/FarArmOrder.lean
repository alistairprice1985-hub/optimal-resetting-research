import FarArmCompare
import ClearTransfer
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

theorem monotone (hc : CompleteUnit R) (p : Family c b d e W₁) (q : Family c b d e W₂)
    (a : 0≤d) (i : 0<r) (j : 0<s) (m : listed c b d e r s W₁ W₂) :
    r*p.moment 0 r ≤ s*q.moment 0 s := by
  have t:=p.series r i
  have v:=q.series s j
  have x:=t.eqn 0
  have y:=v.eqn 0
  have n:=BarrierCap.differences hc v j 0
  rw [t.seed] at x
  rw [v.seed] at y n
  have := (compTree hc x y m n i).2.2.1 0 ⟨le_refl _,a⟩
  dsimp only [gapTree,changeAt] at this
  unfold Family.moment
  grind

theorem known (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (v : Network c b d e (unit R)) (p : Family c b d e (unit R)) (j : b+c=1) (i : 0<z) :
    Clear.top E z (d+e) (d-e) (2*b-1)*(1-z^2*p.moment 0 (z^2))=
      Clear.bot E z (d+e) (d-e) := by
  have s : 0<z^2:=by have :=mul_pos i i;grind
  obtain ⟨C₀,B₀,D₀,E₀,m⟩:=v.four hc s
  have k:=p.series _ s
  have t:=k.eqn 0
  rw [k.seed] at t
  have h:=solveFactor hc m t
  have l:=Clear.transfer e₀ j (Clear.hyper hc e₀ i m.trunk) (Clear.hyper hc e₀ i m.bridge)
    (Clear.hyper hc e₀ i m.back) (Clear.hyper hc e₀ i m.side)
  rw [←Clear.expand e₀ j,←l,Clear.bot,←(Clear.doubleC e₀ z d e).1]
  have :=congrArg (fun x=>4*(Clear.C E z d*Clear.C E z e)*x) h
  unfold Family.moment
  grind (ematch := 0)
#print axioms known

end FarArm

