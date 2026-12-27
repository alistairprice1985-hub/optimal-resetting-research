import SemigroupTransfer
import SemigroupC0

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem EdgeC.sub (p : EdgeC L f) (q : EdgeC L g) : EdgeC L (pair (-1) f g) := by
  intro x i ε y
  obtain ⟨δ,l,k⟩ := splitTol y (show (0:R)<2 by grind)
  obtain ⟨a,j,r₁⟩ := p x i δ l
  obtain ⟨b,h,r₂⟩ := q x i δ l
  obtain ⟨d,t,u,v⟩ := smaller j h
  refine ⟨d,t,?_⟩
  intro z s o w
  have := r₁ z s (by grind) (by grind)
  have := r₂ z s (by grind) (by grind)
  unfold pair;grind

theorem C₀.sub (p : C₀ c b d e U) (q : C₀ c b d e V) : C₀ c b d e (mix (-1) U V) := by
  refine ⟨p.tr.sub q.tr,p.br.sub q.br,p.ba.sub q.ba,p.si.sub q.si,?_,?_,?_⟩
  · dsimp only [mix,pair];rw [p.tip,q.tip];grind
  · dsimp only [mix,pair];have := p.fork;have := q.fork;grind
  dsimp only [mix,pair];rw [p.joint,q.joint]

theorem Frame.domain (D₀ : Frame c b d e r W) (N:Ultra R) (p : C₀ c b d e U)
    (q : C₀ c b d e V) :
    Derivative D₀ N U V ↔ Acts c b d e r W U V := by
  have f := D₀.comp
  have g := D₀.net.lengths
  have h := q.strong f g
  constructor
  · intro t
    obtain ⟨A,k⟩ := D₀.resolvent (((p.sub q).strong f g).reg f)
    have r := k.strong
    have b := k.derivative (((r.c₀ f g).sub (p.sub q)).strong f g) D₀ N
    have a := b.inject (r.reg f) ((p.strong f g).reg f) t (by
      intro z
      simp only [Spot.mixAt]
      grind)
    refine k.transfer f a ?_
    intro z
    simp only [Spot.mixAt]
    rw [a z]
    grind
  exact fun a => a.derivative h D₀ N

#print axioms Frame.domain
end Stopped
