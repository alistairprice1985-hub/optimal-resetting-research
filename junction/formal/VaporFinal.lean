import VaporLow
import VaporUnion
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
/-- Subtract the principal parts up to the spectral cutoff, counting
all indices, including repeated pole positions and zero residues.
The remaining map has all-order germs throughout the closed disk.
The weights enter the bound only through the positive real-axis sum. -/
theorem Pool.remainder (p : Pool μ ω s K V) (hs : 0≤s) (hk : 0<K) (hp : 0<δ)
    (small : ∀ i,i<n → μ i≤64*δ) (big : ∀ i,64*δ≤skip μ n i)
    (g : ∀ z,mag z≤288*δ → ∀ j,Germ j B z)
    (b : ∀ z,mag z≤288*δ → mag (B z)≤M)
    (r : ∀ i,i<n → (B (real (-(μ i)))).im=0) :
    ∃ D : Map R, (∀ z,mag z≤48*δ → ∀ j,Germ j D z) ∧
      (∀ z,mag z≤48*δ → mag (D z)≤2^3*M*(K⁻¹*(V (K⁻¹*(32*δ))).v)) ∧
      ∀ x,0<x → x<48*δ → B (real x)*real (K⁻¹*(V (K⁻¹*x)).v)=
        D (real x)+real (chunk μ (fun i => ω i*(B (real (-(μ i)))).re) n 0 x) := by
  obtain ⟨E,q,j,t⟩ := p.vaporLow hs hp small g b r
  have y := p.rest hs hk n
  let A := Pole.value (skip μ n) (Pole.residues (skip ω n))
  refine ⟨fun z => E z+B z*A z,?_,?_,?_⟩
  · intro z l k
    exact (q z l k).add ((g z (by grind) k).mul ((y.vaporFar hs hp big l).1 k))
  · intro z l
    have i := b z (by grind)
    have e := (y.vaporFar hs hp big l).2
    rw [vaporCost δ hk] at e
    have m := le_trans (magNN _) i
    have a : 0≤chunk μ ω n 0 (32*δ) := by
      rw [chunkZero]
      exact Count.sum_nn (fun i _ => p.positive hs i (by grind))
    have h : 0≤K⁻¹*(V (K⁻¹*(32*δ))).v := by have := magNN (A z);unfold A at this;grind
    exact vaporUnion m a h (j z l) i e
  intro x xp _
  dsimp only [A]
  rw [p.strip hs xp]
  exact vaporIdentity (t x xp)
#print axioms Pool.remainder
end Prism.Backdrop
