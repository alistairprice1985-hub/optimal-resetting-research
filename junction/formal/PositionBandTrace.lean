import PositionPatch
import RippleLarge
import RippleChart

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper Ripple Switch.BM
namespace PositionBand
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J E : R → R}
variable {Z : Nat → R} {θ φ : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}
variable {ξ ζ η κ a₁ a₂ B₁ B₂ τ : R}
variable {D₀ : Nat → R} {v₀ v₁ v₂ : Nat → R → R}

/-- Bounds on a local drop, normalized at the driven end. -/
theorem fStep (o : Trace w L K r ρ f g) (p : 0≤a) (h : a≤b) (u : b≤L) :
    (b-a)*r*g b≤f a-f b ∧ f a-f b≤(b-a)*r*g a := by
  have v := o.dF.increment o.src.complete p h u (x := -r*g a) (y := -r*g b) (by
    intro x l j
    have := mul_le_mul_of_nonneg_left (o.downG p l (le_trans j u)) o.rate
    have := mul_le_mul_of_nonneg_left (o.downG (le_trans p l) j u) o.rate
    grind)
  grind

theorem gStep (o : Trace w L K r ρ f g) (p : 0≤a) (h : a≤b) (u : b≤L) :
    g a-g b≤(b-a)*K*f a := by
  have v := o.dG.increment o.src.complete p h u (x := -(K*f a)) (y := 0) (by
    intro x l j
    have v : Inside L x := ⟨le_trans p l, le_trans j u⟩
    have := mul_nonneg (o.src.nn _ v) (o.ff x v)
    have := mul_le_mul_of_nonneg_right (o.src.upper x v) (o.ff x v)
    have := mul_le_mul_of_nonneg_left (o.downF p l v.2) (le_of_lt o.src.bound)
    grind)
  grind

theorem fluxBound (o : Trace w L (2*B) r ρ f g)
    (p : 0≤a) (q : 0<ξ) (e : ξ^2=B*r)
    (i : 0<t) (l : a+t≤L) (u : t*ξ=1) :
    r*g a≤3*ξ*f a := by
  have h : a≤a+t := by grind
  have z := (fStep o p h l).1
  have m := mul_le_mul_of_nonneg_left (gStep o p h l) o.rate
  have w := o.ff (a+t) ⟨by grind,l⟩
  have j := mul_le_mul_of_nonneg_left (show t*r*g (a+t)≤f a by grind) (le_of_lt q)
  have f₀ : 2*B*r*t*f a=2*ξ*f a := by
    rw [show 2*B*r*t*f a=2*(B*r)*t*f a by grind,←e,
      show 2*ξ^2*t*f a=2*ξ*(t*ξ)*f a by grind,u];grind
  rw [show ξ*(t*r*g (a+t))=t*ξ*(r*g (a+t)) by grind,u] at j
  grind

theorem fluxReserve (o : Trace w L K r ρ f g) (p : 0<a) (q : 0<ξ) (e : ξ^2=B*r)
    (room : 4*a≤L) (high : ∀ x,a<x → x≤4*a → w x=K)
    (budget : 256*B≤K) (work : 1≤8*a*ξ) : 3*ξ*f a≤r*g a := by
  obtain ⟨t,tp,eq⟩ := splitTol (show (0:R)<1 by grind) (show 0<16*ξ by grind)
  have ta : 2*t≤a := (mul_le_mul_iff_of_pos_right q).mp (by grind)
  have u : a+2*t≤L := by grind
  have d := o.dG.increment o.src.complete (show 0≤a+t by grind) (show a+t≤a+2*t by grind) u
    (x := -K) (y := -(K*f (a+2*t))) (by
      intro x l h
      have v : Inside L x := ⟨by grind,by grind⟩
      have := mul_le_mul_of_nonneg_left (o.cap v) (le_of_lt o.src.bound)
      have := mul_le_mul_of_nonneg_left (o.downF v.1 h u) (le_of_lt o.src.bound)
      rw [high x (by grind) (by grind)]
      grind)
  have h := o.downG (le_of_lt p) (show a≤a+t by grind) (by grind)
  have j := o.gg (a+2*t) ⟨by grind,u⟩
  have b := mul_le_mul_of_nonneg_left (show K*t*f (a+2*t)≤g a by grind) o.rate
  have n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget o.rate)
    (mul_nonneg (le_of_lt tp) (o.ff (a+2*t) ⟨by grind,u⟩))
  have k : 256*B*r*(t*f (a+2*t))=16*ξ*f (a+2*t) := by
    rw [show 256*B*r*(t*f (a+2*t))=256*(B*r)*(t*f (a+2*t)) by grind,←e,
      show 256*ξ^2*(t*f (a+2*t))=16*ξ*(16*ξ*t)*f (a+2*t) by grind,eq];grind
  have m := mul_le_mul_of_nonneg_left
    (fStep o (le_of_lt p) (show a≤a+2*t by grind) u).2 (le_of_lt q)
  have z := congrArg (fun x => x*(r*g a)) eq
  have := mul_nonneg (le_of_lt q) (o.ff a ⟨le_of_lt p,by grind⟩)
  grind (ematch := 0)

#print axioms fluxReserve

end PositionBand
