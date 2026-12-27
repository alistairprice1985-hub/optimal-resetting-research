import PrismDiagonal
import PrismCompare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {H J h₁ j₁' : R → R}

variable {T Y₀ t₀ y₀ : R → R}

theorem squeezeTrace (p : Wave L r ρ a b F f) (q : Wave L s ρ a b G g)
    (k₁ : Wave L t ρ a b T t₀) (k₂ : Wave L y ρ a b Y₀ y₀)
    (u : Back L r ρ H h₁) (v : Back L s ρ J j₁')
    (hc : CompleteUnit R) (h : Density L ρ) (z : 0<L) (j : 0≤a)
    (hr : 0<r) (l : r≤s) (m : s≤t) (k : r≤y) (w : 0<G L)
    (i : Inside L x) : F L * (T x*J x) ≤ T L * (Y₀ x*H x) := by
  have o := endpoint (le_of_lt z)
  have n := normalized q k₁ hc h z (lt_of_lt_of_le hr l) m j i
  have e := diagonal p q u v hc h l i
  have d := p.increase k₂ hc h hr k i
  apply (mul_le_mul_iff_of_pos_left w).mp
  have a₁ := mul_le_mul_of_nonneg_left n (mul_nonneg (p.sign _ o) (v.sign _ i))
  have a₂ := mul_le_mul_of_nonneg_left e (k₁.sign _ o)
  have a₃ := mul_le_mul_of_nonneg_left d
    (mul_nonneg (mul_nonneg (q.sign _ o) (k₁.sign _ o)) (u.sign _ i))
  grind

theorem trace (p : Wave L r ρ a b F f) (q : Wave L s ρ a b G g)
    (k₁ : Wave L t ρ a b T t₀) (k₂ : Wave L y ρ a b Y₀ y₀)
    (hc : CompleteUnit R) (h : Density L ρ) (z : 0<L) (j : 0≤a)
    (hr : 0<r) (l : r≤s) (m : s≤t) (k : r≤y) (w : 0<G L) :
    (y-r)*F L*(T L-G L) ≤ (t-s)*T L*(Y₀ L-F L) := by
  obtain ⟨H,h₁,u⟩ := backward hc z h hr
  obtain ⟨J,j₁',v⟩ := backward hc z h (lt_of_lt_of_le hr l)
  have a₁ := (cross hc k₁.ode v.ode).scale hc ((y-r)*F L)
  have a₂ := (cross hc k₂.ode u.ode).scale hc ((t-s)*T L)
  have V := le_of_lt z
  have e := down (a₂.minus a₁ hc) hc (le_refl _) V (le_refl _) (a:=0) (by
    intro x i j₀
    have q₀ : Inside L x := ⟨i,j₀⟩
    have a := squeezeTrace p q k₁ k₂ u v hc h z j hr l m k w q₀
    have := mul_le_mul_of_nonneg_left a (mul_nonneg (mul_nonneg (show 0≤y-r by grind)
      (show 0≤t-s by grind)) (le_trans zero_le_one (h.floor x q₀)))
    grind)
  rw [Wend (G:=T) v,Wend (G:=Y₀) u,Wzero q k₁ v hc V,Wzero p k₂ u hc V] at e
  grind

theorem Shoot.trace (p : Shoot L ρ a b U) (hc : CompleteUnit R)
    (hr : 0<r) (l : r≤s) (j : s≤t) :
    (U r).v*((U t).v-(U s).v) ≤ (t-s)*(U t).v*(U r).d := by
  let E := (U r).v*((U t).v-(U s).v)
  let W := (t-s)*(U t).v
  have u := ((Moments.Der.const W).mul p.curve.first).sub
    (Moments.Der.id.mul (Moments.Der.const E))
  have hs := lt_of_lt_of_le hr l
  have ht := lt_of_lt_of_le hs j
  have g := upSlope u hr (by
    intro y hy
    obtain ⟨F,f,i,e₁⟩ := p.wave r hr
    obtain ⟨G,g,d,e₂⟩ := p.wave s hs
    obtain ⟨T,t₀,k,e₃⟩ := p.wave t ht
    obtain ⟨Y,y₀,m,e₄⟩ := p.wave y (lt_trans hr hy)
    have h := Prism.trace i d k m hc p.speed p.len p.data hr l j (le_of_lt hy)
      (by rw [e₂]; exact p.pos _ hs)
    rw [e₁,e₂,e₃,e₄] at h
    unfold W E
    grind)
  unfold W E at g
  grind

#print axioms Shoot.trace

end Prism
