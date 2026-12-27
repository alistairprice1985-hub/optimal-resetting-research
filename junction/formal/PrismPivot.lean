import PrismPanel
import PrismSplit
import PrismWhisker
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable (w₃ : Panel w₁ w₂ K b c d e T T₁ T₂ U V s' g' h' l' x' y')
include w₃

theorem Panel.twice : Twice Slit (extra g' h' l' x' y') :=
  ((w₃.cosine.twice.add ((Twice.id.mul w₃.sine.twice).mul w₃.back.regular)).mul
     w₃.short.twice).mul w₃.side.regular

variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

theorem Panel.spine (hk : 1≤K) (i : 0<x) : s' (real x)=real (Witness.segment K S₀ 0 x) := by
  rw [t₀.axis hk i,w₃.path.realAxis _ i,Semiring.one_mul]

theorem Panel.detour (i : 0<x) : turn g' h' l' x' (real x)=real (U₀ 0 x) := by
  rw [turn,w₃.cosine.realAxis _ i,w₃.sine.realAxis _ i,w₃.short.realAxis _ i,
    w₃.back.realAxis _ i,t₀.turn0 _ i,sideFactor]
  apply Bridge.ext <;> simp <;> grind

theorem Panel.junction (i : 0<x) : extra g' h' l' x' y' (real x)=
    real (Moments.convolution U₀ Y₀ 0 x) := by
  rw [extra,w₃.detour t₀ i,w₃.side.realAxis _ i,Witness.convZero,t₀.arm0 _ i]
  apply Bridge.ext <;> simp <;> grind

open Witness

theorem Panel.localClose (hc : CompleteUnit R) (hk : 1≤K)
    (hb : 0≤b) (hl : b≤1) (pc : 0<c) (cut : 1024000*s=1)
    (gap : ¬Mode d (K⁻¹*(32*s)) w₁) (n : Nat) :
    CloseOne s n (scaled s 1 (Witness.segment K S₀)) ∧ CloseOne s n (scaled s 1 U₀) := by
  have hs : 0<s := by grind
  obtain ⟨j,k⟩ := w₃.back.fast _ cut gap
  have q : Shape (turn g' h' l' x') s n :=
    ((shapeEntire w₃.cosine.hol).add (((shapeEntire Bridge.Entire.id).mul
      (shapeEntire w₃.sine.hol)).mul (j n))).mul (shapeEntire w₃.short.hol)
  refine ⟨(shapeEntire w₃.path.hol).close hc hs (segmentLadder hk (t₀.path _))
    (fun _ h => by rw [w₃.spine t₀ hk h]; rfl) ?_,
    q.close hc hs (t₀.turn _) (fun _ h => by rw [w₃.detour t₀ h]; rfl) ?_⟩
  · intro z h
    have := w₃.path.one (by grind) cut h
    grind
  intro z h
  exact whisker cut h (w₃.cosine.one (by grind) cut h) (w₃.sine.two hb hl cut h)
    (w₃.short.one (Field.inv_mul_cancel (by grind)) cut h) (k z h)

#print axioms Panel.localClose

end Prism
