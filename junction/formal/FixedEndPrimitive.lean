import FixedEndProfile
import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}

open Brouwer
variable {js : List (Tile R)}
open Classical in
noncomputable def ramp (x : R) : R := if 0≤x then x else 0

theorem rampScalar {A : (Nat → R) → Prop} {f : (Nat → R) → R}
    (h : Scalar m A f) : Scalar m A (fun p=>ramp (f p)) := by
  classical
  intro p i e k
  obtain ⟨d,j,t⟩ := h p i e k
  refine ⟨d,j,?_⟩
  intro q b m
  have := t q b m
  dsimp only
  unfold ramp
  split <;> split <;> grind

theorem retipI (p : Segment (profile B js) (X+1) K)
    (d : Segment (retip B T js) X T)
    (v : Fitted B (X+1-width js) js (profile B js)) (i : Inside X x) :
    I (retip B T js) x=I (profile B js) x+(T-1024*B)*ramp (x-width js) := by
  classical
  have hc := p.complete
  have u := Pr.primitive d.speed.variation hc
  have w := Pr.primitive p.speed.variation hc
  have w₁ := w.restrict (show X≤X+1 by grind)
  have origin (s : R) (a : 0≤s) (j : s≤X) (h : s≤width js) :
      I (retip B T js) s=I (profile B js) s := by
    have e := u.delta w₁ hc (le_refl _) a j (fun t _ k=>retip.core (by grind))
    rw [d.speed.variation.zero hc (le_of_lt d.len),p.speed.variation.zero hc (le_of_lt p.len)] at e
    grind
  by_cases h : x<width js
  · rw [origin x i.1 i.2 (le_of_lt h)]
    unfold ramp
    rw [if_neg (by grind)]
    grind
  have l := v.length
  have j := i.2
  have e := u.delta (Pr.affine hc X 0 T) hc l (show width js≤x by grind) j
    (fun t a _=> retip.tail (le_of_lt a))
  have f := w₁.delta (Pr.affine hc X 0 (B*1024)) hc l (show width js≤x by grind) j
    (by
      intro t a b
      have := v.last (x:=t-width js) (by grind) (by grind)
      rw [show width js+(t-width js)=t by grind] at this
      exact this)
  have := origin _ l (by grind) (le_refl _)
  unfold ramp
  rw [if_pos (by grind)]
  grind

theorem retipMass (p : Segment (retip B T js) X T) (i : 0≤width js)
    (h : Δ≤X-width js) (a : 0≤Δ) : Δ*T≤p.mass := by
  have hc := p.complete
  have u := p.speed.variation
  have q := Pr.primitive u hc
  have k := rise hc q (le_refl _) i (show width js≤X by grind)
    (fun t l j=>p.nn t ⟨l,by grind⟩)
  rw [u.zero hc (le_of_lt p.len)] at k
  have e := q.delta (Pr.affine hc X 0 T) hc i (show width js≤X by grind) (le_refl _)
    (fun t v _=>retip.tail (le_of_lt v))
  have := mul_le_mul_of_nonneg_right h (le_of_lt p.bound)
  unfold Segment.mass
  grind

#print axioms rampScalar
#print axioms retipI
#print axioms retipMass
end Optical.Taper.End
