import FixedEndParameters
import FixedEndFamily
import FixedEndLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

open Brouwer

/-- The optical lattice on an auxiliary arm with one extra unit of length.
    Only its calibrated tiles are retained. -/
structure Base (G : Join.Grid E₀ n z d s L ε) (κ ℓ B K e Δ T : R) where
  setup : EndSetup G κ ℓ B e
  step : 128*Δ=e
  rate : κ^2*T=K
  cap : 8192*B≤T
  family : Join.Family G 1 (κ*ℓ+1) B (1024*B)
  vary : ∀ x, Inside (κ*ℓ+1) x → Scalar (2*n) (Deck (2*n) (64*z))
    (fun p => I (profile B (family.js p)) x)

theorem plant (hc : CompleteUnit R) (m : EndSetup G₀ κ ℓ B e)
    (step : 128*Δ=e) (rate : κ^2*T=K) (hi : 8192*B≤T) :
    Nonempty (Base G₀ κ ℓ B K e Δ T) := by
  obtain ⟨F,h⟩ := G₀.placeContinuous hc (le_refl (1:R)) (by grind) m.fits m.bp
    (by have :=m.floor;grind) (le_refl _)
  exact ⟨⟨m,step,rate,hi,F,h⟩⟩

namespace Base
variable (F₀ : Base G₀ κ ℓ B K e Δ T)
include F₀

theorem stepPos : 0<Δ := by have :=F₀.step;have :=F₀.setup.ep;grind
theorem hi : 1024*B≤T := by have :=F₀.cap;have :=F₀.setup.bp;grind
theorem last : 1≤T := by have :=F₀.hi;have :=F₀.setup.bp;grind
theorem supply : 16*e*B≤Δ*T := by
  have := mul_le_mul_of_nonneg_left F₀.cap (le_of_lt F₀.stepPos)
  have := mul_nonneg (le_of_lt F₀.stepPos) (show 0≤B by have :=F₀.setup.bp;grind)
  have := congrArg (fun a=>a*B) F₀.step
  grind

theorem widthBound (hp : Deck (2*n) (64*z) p) :
    width (F₀.family.js p)≤E₀ (2*s)-1 := by
  have w := (F₀.family.installed p hp).certificate.size.2
  rw [G₀.power] at w
  exact w

theorem room (hp : Deck (2*n) (64*z) p) :
    Δ≤κ*ℓ-width (F₀.family.js p) := by
  have := F₀.widthBound hp
  have := F₀.setup.room
  have := F₀.step
  grind

theorem fits (hp : Deck (2*n) (64*z) p) :
    width (F₀.family.js p)≤κ*ℓ := by
  have := F₀.stepPos
  have := F₀.room hp
  grind

theorem patch (hp : Deck (2*n) (64*z) p) (he : e≠1) :
    Patch (retip B T (F₀.family.js p)) (width (F₀.family.js p)) Δ T (κ*ℓ) e := by
  have u := F₀.widthBound hp
  have q := F₀.room hp
  have s := F₀.step
  have h := F₀.setup.core
  exact ⟨(F₀.family.installed p hp).fitted.length, by grind, s, by grind,
    fun _ i _=>retip.tail (le_of_lt i)⟩

theorem core (hp : Deck (2*n) (64*z) p) :
    EndFitted B T (κ*ℓ-width (F₀.family.js p)) (F₀.family.js p) (retip B T (F₀.family.js p)) :=
  fitting (F₀.family.installed p hp).fitted _ _

theorem arm (p) (hp : Deck (2*n) (64*z) p) :
    Segment (retip B T (F₀.family.js p)) (κ*ℓ) T :=
  retipSegment (F₀.family.installed p hp).arm (F₀.fits hp)
    F₀.setup.positive F₀.setup.bp F₀.hi

theorem floor (hp : Deck (2*n) (64*z) p) (x : R) (hx : 0≤x) :
    4≤retip B T (F₀.family.js p) x := by
  have h := (F₀.family.installed p hp).certificate.bounds
  rw [G₀.power] at h
  exact retipFloor h F₀.setup.bp (le_of_lt (G₀.setup.exp.pos _)) F₀.setup.floor F₀.hi hx

theorem continuous (x : R) (hx : Inside (κ*ℓ) x) :
    Scalar (2*n) (Deck (2*n) (64*z)) (fun p=>I (retip B T (F₀.family.js p)) x) :=
  retipScalar F₀.family F₀.vary F₀.arm hx

theorem mass (hp : Deck (2*n) (64*z) p) : Δ*T≤(F₀.arm p hp).mass :=
  retipMass (F₀.arm p hp) (F₀.family.installed p hp).fitted.length (F₀.room hp) (le_of_lt F₀.stepPos)

#print axioms plant
#print axioms floor
#print axioms continuous
#print axioms mass
end Base
end Optical.Taper.End
