import NimbusLow
import NimbusUnion
import NimbusFar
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
/-- Clear an initial block of real poles, normalized factor by factor at δ.
Only the lower cutoff for the remaining poles is needed. The upper cutoff
is retained in this interface to match the two halves of the split. -/
theorem Pool.clearArm {U : R → YLow.Jet R} {m : Nat} (p : Pool μ ω s K U)
    (hs : 0≤s) (hk : 0<K) (hp : 0<δ)
    (_small : ∀ i,i<m → μ i≤400*δ) (big : ∀ i,m≤i → 400*δ<μ i) :
    ∃ G : Map R, (∀ z,mag z≤288*δ → ∀ j,Germ j G z) ∧
      (∀ z,mag z≤288*δ → mag (G z)≤2^(10*m+4)*(K⁻¹*(U (K⁻¹*(32*δ))).v)) ∧
      (∀ x,0≤x → x≤64*δ → (G (real (-x))).im=0) ∧
      ∀ x,0<x → G (real x)=real (Tower.product μ δ m x*(K⁻¹*(U (K⁻¹*x)).v)) := by
  obtain ⟨E,g,l,r,b⟩ := p.nimbusLow hs hp m
  obtain ⟨Q,k,t,d⟩ := clearProduct (m:=m) hp (fun i _ => p.pos i)
  have y := p.rest hs hk m
  have j : ∀ i,400*δ≤skip μ m i := fun i => le_of_lt (big (m+i) (by omega))
  let A := Pole.value (skip μ m) (Pole.residues (skip ω m))
  refine ⟨fun z => E z+Q z*A z,?_,?_,?_,?_⟩
  · intro z h n
    exact (g z h n).add ((k z h n).mul ((y.NimbusFar hs hp j h).1 n))
  · intro z h
    have v := (y.NimbusFar hs hp j h).2
    rw [vaporCost δ hk] at v
    have a : 0≤chunk μ ω m 0 (32*δ) := by
      rw [chunkZero]
      exact Count.sum_nn (fun i _ => p.positive hs i (by grind))
    exact nimbusUnion a (l z h) (t z h) v
  · intro x xp q
    have a : (A (real (-x))).im=0 := y.NimbusAxis hp j xp q
    simp only [addIm,mulIm,r,d,a,realIm]
    grind
  intro x xp
  dsimp only [A]
  rw [b x xp,d,p.strip hs xp]
  apply Bridge.ext <;> simp <;> grind
#print axioms Pool.clearArm
#print axioms clearProduct
end Prism.Backdrop
