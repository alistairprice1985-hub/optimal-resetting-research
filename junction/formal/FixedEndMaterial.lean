import FixedEndBuild
import FixedEndSmooth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

open Brouwer

/-- Physical realization and its approximation. Boundary.Design
    encodes in particular the unit-collar realization. -/
structure Material (G : Join.Grid E₀ n z d s L ε) (κ ℓ B K e Δ T : R) (mode : Boundary.Design R)
    extends Base G κ ℓ B K e Δ T where
  raw : ∀ p, Deck (2*n) (64*z) p →
    Segment (physical κ (retip B T (family.js p))) ℓ K
  radius : R
  bound : Envelope L ℓ K radius (e*ε/2)
  small : radius≤1
  speed : (Nat → R) → R → R
  stable : Bern.UniformOn (2*n) (Deck (2*n) (64*z)) ℓ (fun p=>I (speed p))
  seg : ∀ p, Deck (2*n) (64*z) p → Segment (speed p) ℓ K
  solver : ∀ p, ∀ hp : Deck (2*n) (64*z) p, Solver (seg p hp)
  member : ∀ p, Deck (2*n) (64*z) p → mode.accepts (speed p)
  close : ∀ p, Deck (2*n) (64*z) p →
    nearWeight ℓ radius (physical κ (retip B T (family.js p))) (speed p)

theorem materialize (hc : CompleteUnit R) (F₀ : Base G₀ κ ℓ B K e Δ T)
    (mode : Boundary.Design R) : Nonempty (Material G₀ κ ℓ B K e Δ T mode) := by
  classical
  have h (p) (hp : Deck (2*n) (64*z) p) :
      Segment (physical κ (retip B T (F₀.family.js p))) ℓ K :=
    physicalFloor (F₀.arm p hp) F₀.setup.scale (F₀.floor hp) rfl (by rw [F₀.rate];exact le_refl _)
  have g := h _ (Deck.null (by have :=G₀.zp;grind))
  have v : 0<e*ε/2 := by
    have := mul_pos F₀.setup.ep G₀.ep
    have : e*ε=2*(e*ε/2) := by grind
    grind
  obtain ⟨u,a,b⟩ := Boundary.fitting g.bound v F₀.setup.gridSpan ℓ
  obtain ⟨V,r,j⟩ := mode.approximate hc g.len g.bound a.ep h
    (fun _ h₁=>Boundary.scaledFamily F₀.setup.kp rfl F₀.arm h F₀.continuous h₁)
  exact ⟨⟨F₀,h,u,a,b,V,r,fun p q=>(j p q).1,
    fun p q=>Classical.choice (solverExists (j p q).1),
    fun p q=>(j p q).2.1,fun p q=>(j p q).2.2⟩⟩

#print axioms materialize

namespace Material
variable (a : Material G₀ κ ℓ B K e Δ T mode)

theorem disk (hp : Deck (2*n) (64*z) p) :
    Lens.Accuracy B d ℓ κ⁻¹ (Lens.reserve n) (a.speed p) (mask d p) (2*n+1) := by
  have c := a.setup
  have h := finiteMasked hp (G₀:=G₀) (a.family.installed p hp)
    (a.toBase.core hp) (a.toBase.fits hp) a.toBase.last c.bp c.wide c.tiny c.cells
  exact smoothDisk c (a.raw p hp) (a.seg p hp) a.bound (a.close p hp) h

noncomputable def unscaled (p : Nat→R) (r : R) : R := by
  classical
  exact if hp : Deck (2*n) (64*z) p then r*(a.solver p hp).model.rho r else 0

noncomputable def Y (p : Nat→R) (r : R) : R := κ⁻¹*a.unscaled p r

theorem actual (hp : Deck (2*n) (64*z) p) (r : R) :
    a.unscaled p r = r*(a.solver p hp).model.rho r := by
  classical
  unfold unscaled
  exact dif_pos hp

theorem report (hp : Deck (2*n) (64*z) p) (r : R) :
    κ*a.Y p r = r*(a.solver p hp).model.rho r := by
  unfold Y
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show κ≠0 by have :=a.setup.kp;grind),
      Semiring.one_mul,a.actual hp]

theorem scalar (hr : 0≤r) : Scalar (2*n) (Deck (2*n) (64*z)) (fun p=>a.Y p r) :=
  (Scalar.const κ⁻¹).mul (responseContinuous a.seg a.solver a.stable (fun _ hp=>a.actual hp) hr)

#print axioms disk
#print axioms report
#print axioms scalar
end Material
end Optical.Taper.End
