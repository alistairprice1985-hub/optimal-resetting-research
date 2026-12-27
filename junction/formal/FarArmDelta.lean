import FarArmBalance
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem expLine (e₀ : Switch.BM.Exponential E) (a : R) :
    Short.D (fun x=>E (a*x)) (fun x=>a*E (a*x)) := short (e₀.linear a)

theorem strictDelta (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E) (l : 0<h) :
    0<1-(E (-h))^2-2*h*E (-h) := by
  have d : Short.D (fun x=>E x-E (-x)-2*x) (fun x=>E x+E (-x)-2):=by
    have i:=((expLine e₀ 1).sub (expLine e₀ (-1))).sub (scale Short.D.id 2)
    rw [show (fun x=>E (1*x)-E (-1*x)-2*x)=(fun x=>E x-E (-x)-2*x) by
      funext x;rw [Semiring.one_mul,show -1*x= -x by grind]] at i
    exact i.eq (by intro x _;rw [Semiring.one_mul,show -1*x= -x by grind];grind)
  have p:=rise hc d (le_refl _) l (by rw [show -(0:R)=0 by grind];grind) (by
    intro t a _
    have g:=e₀.strict (show -t<t by grind)
    have i:=e₀.inverse t
    have o:=mul_pos (show 0<E t-E (-t) by grind) (show 0<E t-E (-t) by grind)
    have m:=e₀.pos t
    have n:=e₀.pos (-t)
    by_cases s : 2<E t+E (-t)
    · grind
    have :=mul_nonneg (show 0≤E t+E (-t)+2 by grind) (show 0≤2-(E t+E (-t)) by grind)
    grind)
  have :=mul_pos p (e₀.pos (-h))
  have :=e₀.inverse h
  grind

theorem choose (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E) (l : 0≤h) :
    ∃ A B,Balance h (E (-h)) A B := by
  by_cases k : h=0
  · subst h
    refine ⟨0,0,le_refl _,le_refl _,le_refl _,?_,?_,fun _=>⟨rfl,rfl⟩⟩ <;>
      dsimp only [Qval] <;>grind
  have v:=e₀.mono (show -h≤0 by grind)
  rw [e₀.zero] at v
  exact balanced (by grind) (e₀.pos _) v (by have :=e₀.lower (-h);grind)
    (strictDelta hc e₀ (by grind))
#print axioms choose

end FarArm

