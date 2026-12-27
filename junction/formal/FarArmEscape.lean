import FarArmLimits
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
def Escapes (N₀ : Ultra R) (f : R→R) := ∀ x,N₀.ev (fun h=>x<f h)

theorem dichotomy (hc : CompleteUnit R) (p : N₀.ev (fun h=>0≤f h)) :
    Escapes N₀ f ∨ ∃ x,0≤x ∧ Lim N₀ f x := by
  by_cases t : Escapes N₀ f
  · exact .inl t
  have bound : ∃ y, N₀.ev (fun h=> ¬ y<f h):=by
    apply Classical.byContradiction
    intro k
    exact t (by intro x; rcases N₀.decide (fun h=>x<f h) with b|b
                · exact b
                exact False.elim (k ⟨x,b⟩))
  obtain ⟨y,i⟩:=bound
  obtain ⟨_,u,v⟩:=often (both p i)
  obtain ⟨x,l⟩:=Stopped.compact hc N₀ (f:=f) (by grind : 0<y+1)
    (expand (both p i) (by intro h e;grind))
  exact .inr ⟨x,(Lim.const N₀ _).le l p,l⟩

theorem growth (p : N₀.ev (fun h=>0<h ∧ 1≤h*f h)) : Escapes N₀ f := by
  intro x
  have a:=(Lim.tiny N₀).mul (Lim.const N₀ x)
  rw [Semiring.zero_mul] at a
  apply expand (both p (a 1 zero_lt_one))
  intro h q
  have :=q.2.2
  apply (mul_lt_mul_iff_of_pos_left q.1.1).mp
  grind

def tail (E : R→R) (x z : R) := E (-2*x*z)

theorem dull (e₀ : Switch.BM.Exponential E) (j : 0<x) (k : 0<d) (m : x<2*y)
    (l : (d*x)⁻¹<t) : tail E t y<d := by
  have p:=mul_pos k j
  have u:=mul_lt_mul_of_pos_left l p
  rw [Field.mul_inv_cancel (by grind)] at u
  have t₀:=lt_trans (inv_pos_iff.mpr p) l
  have q:=mul_lt_mul_of_pos_left m (mul_pos k t₀)
  have a:=mul_le_mul_of_nonneg_left (e₀.lower (2*t*y)) (le_of_lt (e₀.pos (-2*t*y)))
  rw [←e₀.add,show -2*t*y+2*t*y=0 by grind,e₀.zero] at a
  have w:=mul_le_mul_of_nonneg_left a (le_of_lt k)
  have :=mul_lt_mul_of_pos_left (show 1<d*(1+2*t*y) by grind) (e₀.pos (-2*t*y))
  unfold tail
  grind (ematch := 0)

theorem escapes (e₀ : Switch.BM.Exponential E) (p : Escapes N₀ f) (l : Lim N₀ g z)
    (i : 0<z) : Lim N₀ (fun h=>tail E (f h) (g h)) 0 := by
  intro d k
  have a:=above ((Lim.const N₀ 2).mul l) (show z<2*z by grind)
  apply expand (both a (p ((d*z)⁻¹)))
  intro h q
  have y : 0<tail E (f h) (g h):=e₀.pos _
  have :=dull e₀ i k q.1 q.2
  unfold DiskProof.Close;grind
#print axioms escapes

end FarArm

