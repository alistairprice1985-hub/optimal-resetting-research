import FarArmTrace
import FarArmRates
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
theorem pick {α : Type} (initial : α) {P : R→α→Prop} (v : N₀.ev (fun h=>∃x,P h x)) :
    ∃w:R→α,N₀.ev (fun h=>P h (w h)) := by
  classical
  refine ⟨fun h=> if i : ∃x,P h x then Classical.choose i else initial,?_⟩
  apply expand v
  intro h y
  dsimp only
  rw [dif_pos y]
  exact Classical.choose_spec y

theorem Trace.unique (j : Trace E p ε μ a z x) (k : Trace E p ε μ a z y) : x=y := by
  have same:=j.eq.trans k.eq.symm
  have h:=(mul_le_mul_iff_of_pos_left j.pos).mp (show total E p ε μ a z*(1-x)≤total E p ε μ a z*(1-y) by rw [same];exact le_refl _)
  have i:=(mul_le_mul_iff_of_pos_left j.pos).mp (show total E p ε μ a z*(1-y)≤total E p ε μ a z*(1-x) by rw [same];exact le_refl _)
  grind (ematch := 0)

theorem squeeze (l : Lim N₀ f x) (m : Lim N₀ g x)
    (h : N₀.ev (fun t=>f t≤F t ∧ F t≤g t)) : Lim N₀ F x := by
  intro d i
  apply expand (both (both (l d i) (m d i)) h)
  intro t k
  unfold DiskProof.Close at *
  grind

theorem squeezeLimits (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (q : Face E N₀ d₀ e₀' p ε μ a) (lp : Lim N₀ p₀ p) (lz : Lim N₀ z₀ z)
    (i : 0<z) (v : N₀.ev (fun h=>Fits E (p₀ h) (d₀ h) (e₀' h) h (Y₀ h))) :
    ∃ y, Lim N₀ (fun h=>Y₀ h ((z₀ h)^2)) y ∧ Trace E p ε μ a z y := by
  have o := expand (both v (above lz i)) (Q:= fun h=>∃x y,
      UnitRelation E (p₀ h) (d₀ h) (e₀' h) (z₀ h) x ∧
      UnitRelation E (p₀ h) (d₀ h) (e₀' h) ((1+h)*(z₀ h)) y ∧
      x≤Y₀ h ((z₀ h)^2) ∧ Y₀ h ((z₀ h)^2)≤y) (fun h k=>k.1 _ k.2)
  obtain ⟨f,u⟩:=pick 0 o
  obtain ⟨g,t⟩:=pick 0 u
  have lr:=((Lim.const N₀ 1).add (Lim.tiny N₀)).mul lz
  rw [Semiring.add_zero,Semiring.one_mul] at lr
  obtain ⟨x,j,m⟩:=fromUnit hc e₀ q lp lz i (y₀:=f) (expand t (fun _ a=>a.1))
  obtain ⟨y,k,n⟩:=fromUnit hc e₀ q lp lr i (y₀:=g) (expand t (fun _ a=>a.2.1))
  rw [n.unique m] at k
  exact ⟨x,squeeze j k (expand t (fun _ a=>a.2.2)),m⟩
#print axioms squeezeLimits
end FarArm

