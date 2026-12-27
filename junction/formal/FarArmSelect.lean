import FarArmCase
import FarArmFaces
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
def Series (E : R→R) (N₀ : Ultra R) (δ : R) (z₀ p₀ d₀ e₀' : R→R) (Y₀ : R→R→R) :=
  N₀.ev (fun h=>Data E δ h (z₀ h) (p₀ h) (d₀ h) (e₀' h) (Y₀ h))

theorem Series.face (s₀ : Series E N₀ δ z₀ p₀ d₀ e₀' Y₀) (hc : CompleteUnit R)
    (e₀ : Switch.BM.Exponential E) :
    ∃ p ε μ a, Lim N₀ p₀ p ∧ Face E N₀ d₀ e₀' p ε μ a := by
  have k:=expand s₀ (Q:=fun h=> -1≤p₀ h ∧ p₀ h≤1) (fun _ a=>a.split)
  obtain ⟨p,i⟩:=Stopped.compact hc N₀ zero_lt_one k
  have r : -1≤p ∧ p≤1:=⟨(Lim.const N₀ _).le i (expand k (fun _ a=>a.1)),
    i.le (Lim.const N₀ _) (expand k (fun _ a=>a.2))⟩
  have u : N₀.ev (fun h=>0<h):=N₀.small _ ⟨1,zero_lt_one,fun _ v _=>v⟩
  have t:=split (expand s₀ (Q:=fun h=>1≤h*d₀ h ∨ 1≤h*e₀' h) (fun _ a=>a.long))
  rcases t with b|b
  · have l:=growth (both u b)
    rcases dichotomy hc (f:=e₀') (expand s₀ (fun _ a=>a.pos.2)) with m|⟨x,y,m⟩
    · exact ⟨_,_,_,_,i,doubleInf e₀ r l m⟩
    exact ⟨_,_,_,_,i,firstInf e₀ r l m y⟩
  have l:=growth (both u b)
  rcases dichotomy hc (f:=d₀) (expand s₀ (fun _ a=>a.pos.1)) with m|⟨x,y,m⟩
  · exact ⟨_,_,_,_,i,doubleInf e₀ r m l⟩
  exact ⟨_,_,_,_,i,secondInf e₀ r m l y⟩

theorem Series.center (s₀ : Series E N₀ δ z₀ p₀ d₀ e₀' Y₀) (hc : CompleteUnit R)
    (l : 0<δ) : ∃ z, Lim N₀ z₀ z ∧ 0<z ∧ δ≤z^2 := by
  have t : N₀.ev (fun h=> -20≤z₀ h ∧ z₀ h≤20):=by
    apply expand s₀
    intro h a
    have ⟨v,_,w⟩:=a.rate
    have :=sq_nonneg (a:=z₀ h-20)
    grind (ematch := 0)
  obtain ⟨z,m⟩:=Stopped.compact hc N₀ (by grind : (0:R)<20) t
  have j:=(Lim.const N₀ δ).le (sq m) (expand s₀ (fun _ a=>a.rate.2.1))
  have :=(Lim.const N₀ 0).le m (expand s₀ (fun _ a=>le_of_lt a.rate.1))
  refine ⟨z,m,?_,j⟩
  by_cases b : z=0
  · rw [b] at j;grind
  grind
#print axioms Series.face
#print axioms Series.center
end FarArm

