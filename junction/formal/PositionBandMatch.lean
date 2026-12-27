import PositionBandTrace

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

/-- The Wronskian at the outer end of a common core. -/
theorem wronskian (o : Trace w L K r ρ f g) (v : Trace U S B r σ F G)
    (ap : 0<a) (ll : a≤L) (ss : a≤S) (eq : ∀ x,Inside a x → w x=U x) :
    ρ-σ=g a*F a-G a*f a := by
  have c := o.src.complete
  have d := (((o.dG.restrict ll).product (v.dF.restrict ss) c).minus
    ((v.dG.restrict ss).product (o.dF.restrict ll) c) c)
  have u := d.increment c (le_refl 0) (le_of_lt ap) (le_refl a)
    (x:=0) (y:=0) (by
      intro x l k
      unfold flux
      dsimp only
      rw [eq x ⟨l,k⟩]
      grind (ematch := 0))
  rw [o.f0,v.f0,o.g0,v.g0] at u
  grind (ematch := 0)

/-- The actual cap dominates a continuation at all but very low rates.
    Conversely the excess in normalized units is at most 1/(a ξ). -/
theorem sandwich (o : Trace w L K r ρ f g) (v : Trace U S (2*B) r σ F G)
    (p : 0<a) (q : 0<ξ) (e : ξ^2=B*r)
    (room : 4*a≤L) (high : ∀ x,a<x → x≤4*a → w x=K)
    (budget : 256*B≤K) (work : 1≤8*a*ξ)
    (t₀ : 0<t) (l : a+t≤S) (u : t*ξ=1)
    (eq : ∀ x,Inside a x → w x=U x) :
    r*σ≤r*ρ ∧ a*(r*ρ-r*σ)≤1 := by
  have c : Inside L a := ⟨le_of_lt p,by grind⟩
  have d : Inside S a := ⟨le_of_lt p,by grind⟩
  have j := wronskian o v p c.2 d.2 eq
  have k := mul_le_mul_of_nonneg_right (fluxReserve o p q e room high budget work) (v.ff _ d)
  have m := mul_le_mul_of_nonneg_right (fluxBound v (le_of_lt p) q e t₀ l u) (o.ff _ c)
  have z := congrArg (fun x => r*x) j
  constructor
  · grind (ematch := 0)
  have h := mul_le_mul_of_nonneg_left (v.cap d) (o.gg _ c)
  have := mul_nonneg (v.gg _ d) (o.ff _ c)
  have b := mul_le_mul_of_nonneg_left (show ρ-σ≤g a by grind) (mul_nonneg (le_of_lt p) o.rate)
  have := (o.fRange c).1
  have := o.ff _ c
  grind (ematch := 0)

#print axioms sandwich

end PositionBand
