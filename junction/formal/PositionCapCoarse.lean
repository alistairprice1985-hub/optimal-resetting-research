import PositionCapCost
import BarrierCapMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.PositionCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y W δ ε ρ u α q : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon Precision BarrierCap JunctionLink
variable {w₀ w₁ w₂ : R → R} {f:R→R}


open Short

/-- Keep the exact Green operator costs of the two arms. -/
theorem exactData (hc:CompleteUnit R) (d₀:Segment w₁ d K) (e₀:Segment w₂ e K)
    (sp:Density 1 w₀) (hb:0≤b) (hl:0<c) (u:b+c=1)
    (h:∀ r,0<r → Mean w₀ w₁ w₂ b c d e r (f r)) :
    Data f (d*I w₁ d) (e*I w₂ e) := by
  obtain ⟨C,S,A,B,P,T,V,W,l,j⟩ := regPath hc sp hb hl u
  obtain ⟨x⟩ := solverExists d₀
  obtain ⟨y⟩ := solverExists e₀
  refine ⟨P,T,V,W,x.model.X,y.model.X,j.mean,j.factors,?_,?_,?_⟩
  · exact armCap x.model hc (by rw [x.atZero];exact d₀.massPositive) (le_refl _)
  · exact armCap y.model hc (by rw [y.atZero];exact e₀.massPositive) (le_refl _)
  intro r hr
  exact only hc sp d₀ e₀ hb hl u (le_of_lt hr) (h r hr)
    (RI.solution x y hc hb hl u l j (le_of_lt hr))

/-- At relative barrier two or above, the same dichotomy excludes all
    short arms from the bottom of the frequency range. -/
theorem coarse (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K)
    (bp:0<b) (xd:0<d) (xe:0<e) (dsmall:64*d≤b*c) (esmall:64*e≤b*c)
    (du:d≤W) (eu:e≤W) (cost:64*K*W*d*e≤b*c*A) (vp:0<A)
    (v:Result g hc f) (a:Listed f M q n l) (lev:∀r,0≤r → M≤f r)
    (qt:2≤q) (budget:A≤q^k) : n≤k+24:=by
  let d₀:Segment w₁ d K:=⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩
  let e₀:Segment w₂ e K:=⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩
  obtain ⟨hb,hc',eq,_,_⟩:=g.lengths
  have obj (r)(h:0<r):Mean w₀ w₁ w₂ b c d e r (f r):=
    (v.spatial r (le_of_lt h) _).mpr rfl
  have o:=exactData hc d₀ e₀ g.floor.1 hb hc' eq obj
  have s:=a.spacing hc g xd xe (L:=1) (.inl rfl) obj zero_lt_one (le_refl _) (by grind)
  apply a.count _ qt vp budget
  refine ⟨s.limit,?_⟩
  intro x y z i j h m₁ m₂ m₃
  refine ⟨?_,(s.barrier x y z i j h m₁ m₂ m₃).2⟩
  have mp:0<M:=by
    rw [←m₁,v.positive _ i]
    exact (survival hc (g.solved hc)).1 _ i
  have m₄:(1+1)*M≤f y:=le_trans (mul_le_mul_of_nonneg_right
    (show 1+1≤q by grind) (le_of_lt mp)) m₃
  rcases split hc g bp xd xe du eu cost with ⟨left|right⟩|⟨a1,a2,s₀,sp,scale,sc⟩
  · have z₁:=o.small hc (mul_nonneg (le_of_lt xd) (le_of_lt d₀.massPositive)) i j h m₁ m₂ m₄ mp
    have :=mul_le_mul_of_nonneg_right left (show 0≤z by grind)
    grind
  · have z₂:=o.swap.small hc (mul_nonneg (le_of_lt xe) (le_of_lt e₀.massPositive)) i j h m₁ m₂ m₄ mp
    have :=mul_le_mul_of_nonneg_right right (show 0≤z by grind)
    grind
  obtain ⟨ex,_,_⟩:=balanced (f:=f) hc g xd xe dsmall esmall a1 a2 sp scale
    (fun r p=>(v.spatial _ p _).mpr rfl)
  have sx:s₀≤x:=by
    by_cases h:x≤s₀
    · have :=ex x i h
      have :=lev 0 (le_refl _)
      grind
    grind
  have :=mul_le_mul_of_nonneg_left (show s₀≤z by grind) (le_of_lt vp)
  grind

#print axioms coarse
end Prism.PositionCap
