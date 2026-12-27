import VaporOne
import VaporFar
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
theorem vaporAdd {U Z : C R} {e f : R}
    (l : z*real x=U+real e) (h : z*real y=Z+real f) :
    z*real (x+y)=U+Z+real (e+f) := by
  rw [show z*real (x+y)=z*real x+z*real y by apply Bridge.ext <;> simp <;> grind,l,h]
  apply Bridge.ext <;> simp <;> grind

theorem Pool.vaporLow (p : Pool μ ω s K V) (hs : 0≤s) (hp : 0<δ)
    (small : ∀ i,i<n → μ i≤64*δ)
    (g : ∀ z,mag z≤288*δ → ∀ j,Germ j B z)
    (b : ∀ z,mag z≤288*δ → mag (B z)≤M)
    (r : ∀ i,i<n → (B (real (-(μ i)))).im=0) :
    ∃ D : Map R, (∀ z,mag z≤48*δ → ∀ j,Germ j D z) ∧
      (∀ z,mag z≤48*δ → mag (D z)≤2*M*chunk μ ω n 0 (32*δ)) ∧
      ∀ x,0<x → B (real x)*real (chunk μ ω n 0 x)=D (real x)+
        real (chunk μ (fun i => ω i*(B (real (-(μ i)))).re) n 0 x) := by
  induction n with
  | zero =>
    refine ⟨fun _ => real 0,fun _ _ _ => Germ.const _,?_,?_⟩
    · intro z _
      rw [magReal (le_refl _),chunkZero,Moments.partialSum]
      grind
    intro x _
    rw [chunkZero,chunkZero,Moments.partialSum,Moments.partialSum]
    apply Bridge.ext <;> simp <;> grind
  | succ n ih =>
    obtain ⟨F,a,h,t⟩ := ih (fun i l => small i (by omega)) (fun i l => r i (by omega))
    obtain ⟨G,c,j,v⟩ := vaporOne p.base.hc hp (small n (by omega)) (p.pos n)
      (p.weigh hs n) g b (r n (by omega))
    refine ⟨fun z => F z+G z,fun z l k => (a z l k).add (c z l k),?_,?_⟩
    · intro z l
      have y := h z l
      have k := j z l
      rw [chunkZero] at y
      rw [chunkZero,Moments.partialSum]
      unfold Pole.freq at *
      exact le_trans (magAdd _ _) (by grind)
    intro x xp
    have q := t x xp
    rw [chunkZero,chunkZero] at q
    rw [chunkZero,chunkZero,Moments.partialSum,Moments.partialSum]
    exact vaporAdd q (v x xp)
#print axioms Pool.vaporLow
end Prism.Backdrop
