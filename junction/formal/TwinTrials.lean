import TwinData
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}
variable {P₀ S₀ V₀ W₀:R → R} {Φ : R → R → R}

namespace Panel
variable (a₀ : Panel P₀ S₀ V₀ W₀)
include a₀

theorem upper (vv : 0<v) (l : v≤10000) (xn : 0≤x) (yn : 0≤y) (xh : x≤1) :
    10000*combo v (P₀ v) (S₀ v) (V₀ v) (W₀ v) x y ≤
      20000*v + 5000000000000000*10001*(1+y+v*y) := by
  obtain ⟨a,b,c,d⟩ := a₀.localize _ vv l
  have h := le_of_lt vv
  have := mul_le_mul_of_nonneg_left a h
  have := mul_le_mul_of_nonneg_right b xn
  have := mul_le_mul_of_nonneg_right c yn
  have := mul_le_mul_of_nonneg_right d (mul_nonneg (mul_nonneg h xn) yn)
  have := mul_le_mul_of_nonneg_left xh (mul_nonneg h yn)
  unfold combo;grind

theorem lower (vv : 0<v) (xn : 0≤x) (yn : 0≤y) :
    5000000000000000*(x+y+v*x*y)≤combo v (P₀ v) (S₀ v) (V₀ v) (W₀ v) x y := by
  obtain ⟨a,b,c⟩ := a₀.side _ vv
  have h := le_of_lt vv
  have := mul_nonneg h (a₀.base _ h)
  have := mul_le_mul_of_nonneg_right a xn
  have := mul_le_mul_of_nonneg_right b yn
  have := mul_le_mul_of_nonneg_right c (mul_nonneg (mul_nonneg h xn) yn)
  unfold combo;grind

theorem trial (e₀ : Switch.BM.Exponential E) (d : Data E P₀ S₀ V₀ W₀ p f)
    (pp : Admissible p) : f (rate 10000)<5005000000000000 := by
  have y := pp.pos
  have v : (0:R)<10000 := by grind
  obtain ⟨x,xh⟩ := range e₀ (show 0≤5*(p*10000) by grind)
  obtain ⟨u,uh⟩ := range e₀ (show 0≤p*10000 by grind)
  have h := a₀.upper v (le_refl _) x u xh
  rw [←d.formula 10000 v] at h;grind

theorem low (e₀ : Switch.BM.Exponential E) (d : Data E P₀ S₀ V₀ W₀ p f)
    (pp : 100*p=17) (j : 17*v=50) : f (rate v)<5000000000000000 := by
  have y : 0<v := by grind
  have b₀ : 2*(p*v)=1 := by
    have := congrArg (fun x:R => x*v) pp;grind
  obtain ⟨x,xh⟩ := range e₀ (show 0≤5*(p*v) by grind)
  have h := a₀.upper y (by grind) x (range e₀ (show 0≤p*v by grind)).1 xh
  rw [←d.formula v y] at h
  have := half e₀ b₀
  have := congrArg (fun x:R => x*f (rate v)) j
  have := congrArg (fun x:R => x*tan E (p*v)) j
  grind

theorem origin (d : Data E P₀ S₀ V₀ W₀ p f) (pp : Admissible p) :
    5005000000000000<f 0 := by
  have := a₀.base _ (le_refl _)
  have := pp.1
  rw [d.initial];grind
end Panel
#print axioms Panel.low
end Twin
