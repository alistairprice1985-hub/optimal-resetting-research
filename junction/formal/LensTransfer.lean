import LensBudget
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Witness
variable {S T A₀ I₁ H₁ H₂ : C R}
def chartValue (S T A X Y : C R) := S*X+T*Y+A*(X*Y)

theorem changeEq (z S T A I₁ H₁ H₂ : C R) :
    change z S T A I₁ H₁ H₂ =
    chartValue S T A H₁ H₂-chartValue S T A I₁ (z-real 1) := by
  unfold change chartValue;apply Bridge.ext <;>simp <;>grind

theorem Budget.identity (p : Budget u z S T A₀ I₁ H₁ H₂ ε) :
    shift u z S T A₀ I₁ H₁ H₂*bottom u z S A₀ =
    chartValue S T A₀ H₁ H₂-chartValue S T A₀ I₁ (z-real 1) := by
  rw [shift,show ∀ x y:C R,x*recip y*y=x*(y*recip y) by
    intros;apply Bridge.ext <;>simp <;>grind,recipMul p.pos,changeEq]
  apply Bridge.ext <;>simp <;>grind

theorem Budget.mean (p : Budget u z S T A₀ I₁ H₁ H₂ ε)
    (M MI D : C R)
    (e : (M-MI)*(z*z-real 1)=
      chartValue S T A₀ H₁ H₂-chartValue S T A₀ I₁ (z-real 1))
    (a : D*(z+real 1)=base z S A₀) :
    M-MI=D*(real 1+u)*shift u z S T A₀ I₁ H₁ H₂ := by
  have k := floorSub (z*z) (real 1)
  rw [magReal zero_le_one,magMul] at k
  have j := p.large
  have := mul_le_mul_of_nonneg_right j (magNN z)
  apply Pole.cancel (q:=z*z-real 1) (by grind)
  rw [e,←p.identity,bottom,←a]
  apply Bridge.ext <;>simp <;>grind

variable {F₀ F₁ F₂ F₃ F₄ F₅ F₆ : Map R}
theorem shiftGerm (z : Germ n F₀ u) (s : Germ n F₁ u) (t : Germ n F₂ u)
    (a : Germ n F₃ u) (i : Germ n F₄ u) (j : Germ n F₅ u) (k : Germ n F₆ u)
    (p : 0<sqn (bottom u (F₀ u) (F₁ u) (F₃ u))) :
    Germ n (fun y => shift y (F₀ y) (F₁ y) (F₂ y) (F₃ y) (F₄ y) (F₅ y) (F₆ y)) u := by
  have one := Germ.const (u:=u) (n:=n) (real (1:R))
  have m := z.sub one
  have b : Germ n (fun y => bottom y (F₀ y) (F₁ y) (F₃ y)) u :=
    (m.mul ((a.mul m).add s)).mul (one.add Germ.id)
  have d := ((s.add (a.mul k)).mul (j.sub i)).add ((t.add (a.mul i)).mul (k.sub m))
  exact d.mul ((recipGerm p).comp (g:=fun y => bottom y (F₀ y) (F₁ y) (F₃ y)) b)

theorem valGerm (p : Nat → R) (m n : Nat) (u : C R) : Germ n (valP p m) u := by
  induction m generalizing p with
  | zero => exact Germ.const (real (0:R))
  | succ m ih => exact (Germ.const (real (p 0))).add (Germ.id.mul (ih (drop p)))
#print axioms Budget.mean
#print axioms shiftGerm
end Optical.Lens
