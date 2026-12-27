import NimbusCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
/-- Clear the finite partial sum by a triangular recurrence that remains
polynomial even at a repeated pole. No limiting argument at the poles. -/
theorem Pool.nimbusLow (p : Pool μ ω s K V) (hs : 0≤s) (hp : 0<δ) (n : Nat) :
    ∃ E : Map R, (∀ z,mag z≤288*δ → ∀ j,Germ j E z) ∧
      (∀ z,mag z≤288*δ → mag (E z)≤2^(9*n)*chunk μ ω n 0 (32*δ)) ∧
      (∀ x,(E (real x)).im=0) ∧ ∀ x,0<x →
      E (real x)=real (Tower.product μ δ n x*chunk μ ω n 0 x) := by
  induction n with
  | zero =>
    refine ⟨fun _ => real 0,fun _ _ _ => Germ.const _,?_,fun _ => rfl,?_⟩
    · intro z _
      rw [magReal (le_refl _),chunkZero,Moments.partialSum]
      grind
    intro x _
    rw [chunkZero,Moments.partialSum];grind
  | succ n ih =>
    obtain ⟨E,g,l,r,b⟩ := ih
    obtain ⟨Q,k,t,d⟩ := clearProduct (m:=n) hp (fun i _ => p.pos i)
    refine ⟨fun z => E z*nimbusFactor (μ n) δ z + Q z*real (ω n*(μ n+δ)⁻¹),
      fun z h j => ((g z h j).mul (nimbusGerm _ _ _ _)).add ((k z h j).mul (Germ.const _)),?_,?_,?_⟩
    · intro z h
      have a := l z h
      rw [chunkZero] at a
      rw [chunkZero,Moments.partialSum]
      exact nimbusAdd hp (p.pos n) (p.weigh hs n) a (t z h) h
    · intro x
      dsimp only
      rw [d,nimbusReal]
      simp only [addIm,mulIm,r,realIm]
      grind
    intro x xp
    dsimp only
    rw [b x xp,d,Tower.product,chunkZero,chunkZero,Moments.partialSum]
    exact nimbusExpand (p.pos n) xp _ _
#print axioms Pool.nimbusLow
end Prism.Backdrop
