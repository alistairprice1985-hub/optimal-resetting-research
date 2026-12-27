import TailGeometry
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

def scaledTail (δ:R) (g : Map R) : Map R :=
  fun z => real (δ^2)*g (z*z)

theorem tailScalePrice (p : δ^2≤sqn u₀)
    (e : δ^2*sqn (real 2*u₀*ξ)≤A) : sqn (real (δ^2)*ξ)≤A := by
  rw [sqnMul,sqnMul,sqnReal] at e
  rw [sqnMul,sqnReal]
  have s : 0≤sqn ξ := by unfold sqn;have := sq_nonneg (a:=ξ.re);have := sq_nonneg (a:=ξ.im);grind
  have v := sq_nonneg (a:=δ)
  have := mul_le_mul_of_nonneg_right (show δ^2≤4*sqn u₀ by grind) (mul_nonneg v s)
  grind

theorem tailCauchy (hc : CompleteUnit R) (ap : 0<a) (l : 2*a≤w) (δe : 4*δ=a)
    (d₁ : Count.Disk Z w w 0 r)
    (an : ∀ z, Slit z → Analytic (n+3) f f₁ z)
    (low : 0≤L)
    (bound : ∀ z : C R,a≤4*z.re → mag z≤2*Z →
      mag (f (z*z)) ≤ (256*mag z*mag z*(a^2)⁻¹)^k*L) :
    RadialGrowth (sq (scaledTail δ f₁)) Z r
      (2^(10*(k*2))*((a^2)⁻¹)^(k*2)*L^2) (k*2) := by
  have smooth (z:C R) (h : 0<z.re) := an _ (slitSq (u:=z) h)
  have dp : 0<δ := by grind
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro x y px
    have u := (smooth ⟨x,y⟩ px).regular
    exact ((Germ.const (real (δ^2))).mul
      (u.comp (g:=fun z => z*z) (Germ.id.mul Germ.id))).cont.here.squared
  intro x y edge
  let u : C R := ⟨x,y⟩
  have e : rad Z x y≤r^2 := by rw [edge];exact le_refl _
  have p : 0<u.re := (diskRegion d₁ e).1
  have cir := fun {i j : R} (h : rad 0 i j ≤ δ^2) => tailCircle ap l δe d₁ e h
  have a1 := (smooth _ p).diff.sqArg
  have h : ∀ i j, rad 0 i j ≤ δ^2 →
      Germ 3 (fun z => f (z*z)) (u+C.mk i j) := by
    intro i j h
    have t := (cir h).1
    exact (smooth _ (show 0<(C.mk x y+C.mk i j).re by grind)).diff.sqArg.germ.down
  obtain ⟨P,Q,chart,v⟩ := a1.chart h
  have lo := (cir (i:=0) (j:=0) (by unfold rad; have := square dp;grind)).2.2.2
  have eq : rad 0 x y=sqn u := by unfold rad sqn u;dsimp;grind
  rw [eq]
  apply tailScalePrice (ξ:=f₁ (u*u)) lo
  rw [←v]
  have nn := power_pos (inv_pos_iff.mpr (square ap)) (k*2)
  have s := power_pos (show (0:R)<2 by grind) (10*(k*2))
  have un : 0≤sqn u := le_trans sq_nonneg lo
  apply DiskProof.cauchy hc dp chart (mul_nonneg (mul_nonneg (le_of_lt (mul_pos s nn)) sq_nonneg)
    (High.pow_nn un _))
  intro i j he
  obtain ⟨aa,bb,cc,_⟩ := cir (show rad 0 i j≤δ^2 by rw [he];exact le_refl _)
  exact tailCirclePrice ap cc low (bound _ aa bb)

#print axioms tailCauchy

end Horizon
end Prism
