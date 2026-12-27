import FarArmNormalize
import FarArmPositive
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
def total (E : R→R) (p ε μ a z : R) := numerator E p ε μ a z + base E μ a z

structure Face (E : R→R) (N₀ : Ultra R) (d₀ e₀' : R→R) (p ε μ a : R) : Prop where
  shape : Shape p ε μ a
  limit : ∀ z,0<z → ∀ f, Lim N₀ f z → ∃ x y,
    Lim N₀ (fun h=>tail E (d₀ h) (f h)) x ∧ Lim N₀ (fun h=>tail E (e₀' h) (f h)) y ∧
    full E p x y z = total E p ε μ a z ∧ normal x y = base E μ a z

theorem tailLim (e₀ : Switch.BM.Exponential E) (p : Lim N₀ f x) (q : Lim N₀ g z) :
    Lim N₀ (fun h=>tail E (f h) (g h)) (tail E x z) :=
  expLimit e₀ (((Lim.const N₀ (-2)).mul p).mul q)

theorem doubleInf (e₀ : Switch.BM.Exponential E) (r₀ : -1≤p ∧ p≤1)
    (a₁ : Escapes N₀ d₀) (a₂ : Escapes N₀ e₀') : Face E N₀ d₀ e₀' p 1 0 0 := by
  refine ⟨⟨r₀,.inl rfl,le_refl _,.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro z i f l
  refine ⟨_,_,escapes e₀ a₁ l i,escapes e₀ a₂ l i,?_,?_⟩
  · unfold total numerator base full;grind
  unfold normal base;grind

theorem firstInf (e₀ : Switch.BM.Exponential E) (r₀ : -1≤p ∧ p≤1)
    (a₁ : Escapes N₀ d₀) (a₂ : Lim N₀ e₀' y) (a₃ : 0≤y) : Face E N₀ d₀ e₀' p 1 (2*y) 1 := by
  refine ⟨⟨r₀,.inl rfl,by grind,.inl rfl⟩,?_⟩
  intro z i f l
  refine ⟨_,_,escapes e₀ a₁ l i,tailLim e₀ a₂ l,?_,?_⟩
  · unfold total numerator base full tail
    rw [show (1-2*y)*z=z+(-2*y*z) by grind,show (1*p-2*y)*z=p*z+(-2*y*z) by grind,
      e₀.add,e₀.add]
    grind (ematch := 0)
  unfold normal base tail
  rw [show -(2*y)= -2*y by grind];grind

theorem secondInf (e₀ : Switch.BM.Exponential E) (r₀ : -1≤p ∧ p≤1)
    (a₁ : Lim N₀ d₀ x) (a₂ : Escapes N₀ e₀') (a₃ : 0≤x) : Face E N₀ d₀ e₀' p (-1) (2*x) 1 := by
  refine ⟨⟨r₀,.inr rfl,by grind,.inl rfl⟩,?_⟩
  intro z i f l
  refine ⟨_,_,tailLim e₀ a₁ l,escapes e₀ a₂ l i,?_,?_⟩
  · unfold total numerator base full tail
    rw [show (-1-2*x)*z= -z+(-2*x*z) by grind,show (-1*p-2*x)*z= -(p*z)+(-2*x*z) by grind,
      e₀.add,e₀.add]
    grind (ematch := 0)
  unfold normal base tail
  rw [show -(2*x)= -2*x by grind];grind
#print axioms secondInf
end FarArm

