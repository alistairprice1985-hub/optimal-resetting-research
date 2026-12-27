import FarArmLocal
import FarArmExclude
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
theorem budget (e₀ : Switch.BM.Exponential E)
    (s : Shape p ε μ a) (o : Trace E p ε μ a t v) (i : 0<z) (d : 0<δ)
    (f : 0<h) (j : 0<t) (r : t≤2*z) (m : t^2≤4*z^2)
    (u : x≤3*z*h) (b : jump z y t v≤t^2*cost (δ/2)*x^3) :
    form E p ε μ a z y t ≤ cap E z δ * h^3 := by
  have k:=costPos (show 0<δ/2 by grind)
  have q:=sq_nonneg (a:=t)
  have j₁:=le_trans b (mul_le_mul_of_nonneg_left (cubicMonotone u) (mul_nonneg q k))
  have j₂:=le_of_lt (power_pos (mul_pos (show 0<3*z by grind) f) 3)
  have j₃:=le_trans j₁ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m k) j₂)
  rw [expandForm o]
  have p₀:=mul_le_mul_of_nonneg_left j₃ (le_of_lt o.pos)
  have l:=boundTotal e₀ s j r
  have t₀:=mul_nonneg (mul_nonneg (le_trans q m) k) j₂
  apply le_trans p₀
  apply le_trans (mul_le_mul_of_nonneg_right l t₀)
  unfold cap
  grind (ematch := 0)

theorem Series.absurd (seq : Series E N₀ δ z₀ p₀ d₀ e₀' Y₀)
    (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E) (d : 0<δ) : False := by
  obtain ⟨p,ε,μ,a,l,q⟩:=seq.face hc e₀
  obtain ⟨z,u,i,w⟩:=seq.center hc d
  have k:=expand seq (Q:=fun h=>Fits E (p₀ h) (d₀ h) (e₀' h) h (Y₀ h)) (fun _ b=>b.fitted)
  obtain ⟨y,b,o⟩:=squeezeLimits hc e₀ q l u i k
  have upper (h : R) (j : 0<h) (s : h<z/4) (t : R) (a₁ : t=z+h ∨ t=z-h) :
      form E p ε μ a z y t ≤ cap E z δ*h^3 := by
    obtain ⟨m,n,r,v,m₁,m₂⟩:=near w j s a₁
    obtain ⟨x,c,g⟩:=squeezeLimits hc e₀ q l (Lim.const N₀ t) m k
    have a₂:=passing u b c (expand seq (fun _ data=>data.touch)) r
    rcases a₂ with t₁|t₂
    · exact budget e₀ q.shape g i d j m n v m₁ t₁
    exact budget e₀ q.shape g i d j m n v m₂ t₂
  have touch : Touch (form E p ε μ a z y) z (z/4) (cap E z δ):=
    ⟨atCenter o,by grind,capPos e₀ i d,fun h j s=>⟨upper _ j s _ (.inl rfl),upper _ j s _ (.inr rfl)⟩⟩
  have x : 0<z^2*(1-y):=mul_pos (power_pos i 2) (by have :=o.range.2;grind)
  exact exclude hc e₀ q.shape i x y touch
#print axioms Series.absurd
end FarArm

