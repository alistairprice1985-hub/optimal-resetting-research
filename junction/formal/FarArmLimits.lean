import StoppedChoice
import FarArmDifferential
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Stopped
variable {N₀ : Ultra R} {P₀ Q₀ : R→Prop} {p₀ z₀ d₀ e₀' x₀ y₀ : R→R}
variable {Y₀ : R→R→R}

theorem split (p : N₀.ev (fun h=>P₀ h ∨ Q₀ h)) : N₀.ev P₀ ∨ N₀.ev Q₀ := by
  rcases N₀.decide P₀ with x|x
  · exact .inl x
  exact .inr (expand (both p x) (by intro _ _;grind))

theorem neg (l : Lim N₀ f a) : Lim N₀ (fun h=> -f h) (-a) := by
  intro d i
  exact expand (l d i) (by intro x h;unfold DiskProof.Close at *;grind)

theorem sq (l : Lim N₀ f a) : Lim N₀ (fun h=>(f h)^2) (a^2) := by
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  exact l.mul l

theorem cube (l : Lim N₀ f a) : Lim N₀ (fun h=>(f h)^3) (a^3) := by
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  exact (l.mul l).mul l

theorem above (l : Lim N₀ f a) (v : b<a) : N₀.ev (fun h=>b<f h) :=
  expand (l (a-b) (by grind)) (by intro h y;unfold DiskProof.Close at y;grind)

theorem weaker (e₀ : Switch.BM.Exponential E) (i : 0<d) (p : (E x+d)*t<d)
    (q : 0<t) (l : DiskProof.Close x t y) : DiskProof.Close (E x) d (E y) := by
  unfold DiskProof.Close at *
  have xp:=e₀.pos x
  have v:=mul_pos xp q
  have m : t<1:=by
    by_cases a : 1≤t
    · have :=mul_le_mul_of_nonneg_left a (le_of_lt i)
      grind
    grind
  have a:=mul_le_mul_of_nonneg_left (e₀.lower (x-y)) (le_of_lt (e₀.pos y))
  have b:=mul_le_mul_of_nonneg_left (e₀.lower (y-x)) (le_of_lt xp)
  rw [←e₀.add,show y+(x-y)=x by grind] at a
  rw [←e₀.add,show x+(y-x)=y by grind] at b
  have :=mul_le_mul_of_nonneg_left (show -t≤x-y by grind) (le_of_lt (e₀.pos y))
  have :=mul_le_mul_of_nonneg_left (show -t≤y-x by grind) (le_of_lt xp)
  have :=mul_pos i q
  refine ⟨by grind,?_⟩
  apply (mul_lt_mul_iff_of_pos_left (show 0<1-t by grind)).mp
  grind (ematch := 0)

theorem expLimit (e₀ : Switch.BM.Exponential E) (l : Lim N₀ f x) :
    Lim N₀ (fun h=>E (f h)) (E x) := by
  intro d i
  have j:=e₀.pos x
  have k : 0<E x+d:=by grind
  have a : 0<(E x+d)⁻¹*d:=mul_pos (inv_pos_iff.mpr k) i
  obtain ⟨t,u,v,_⟩:=smaller a a
  have p:=mul_lt_mul_of_pos_left v k
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul] at p
  exact expand (l t u) (fun _ g=>weaker e₀ i p u g)
#print axioms expLimit

end FarArm

