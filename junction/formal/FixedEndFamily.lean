import FixedEndPrimitive
import FixedEndRaw
import ProfileMain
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
variable {G₀ : Join.Grid E₀ n z d s L ε}

open Lattice Brouwer

theorem widthScalar (F : Join.Family G₀ 1 (X+1) B (1024*B)) :
    Scalar (2*n) (Deck (2*n) (64*z)) (fun p=>width (F.js p)) := by
  let P := fun p=>synth G₀.a (mask d p) (2*n+1)
  let y := E₀ (-2*(G₀.h*d))
  let t := E₀ (2*(G₀.h*d))
  have h (i : Nat) : Scalar (2*n) (Deck (2*n) (64*z)) (fun p=>P p i) :=
    Lattice.continuous (P:=fun p=>mask d p) G₀.a
      (fun j _=>maskContinuous (2*n) (64*z) d j) i
  have l := G₀.step
  have i : 0≤y := le_of_lt (G₀.setup.exp.pos _)
  have j : y≤1 := le_trans (G₀.setup.exp.mono (x:= -2*(G₀.h*d)) (y:=0) (by grind)) (by rw [G₀.setup.exp.zero];exact le_refl _)
  have a (p : Nat→R) (hp : Deck (2*n) (64*z) p) : Plan (P p) G₀.N 1 y :=
    (F.installed p hp).plan
  have k := Bank.seed h a
  have v : Scalar (2*n) (Deck (2*n) (64*z))
      (fun p=>coreWidth (P p) G₀.N 1 y t G₀.k) :=
    k.span i j G₀.inv (k.firstScalar i j (h 0) 1) (fun p hp=>(a p hp).start) G₀.k
  exact Cells.same (fun p hp=>(F.installed p hp).widthEq) v

theorem retipScalar (F : Join.Family G₀ 1 (X+1) B (1024*B))
    (h : ∀ x,Inside (X+1) x→Scalar (2*n) (Deck (2*n) (64*z))
      (fun p => I (profile B (F.js p)) x))
    (q : ∀ p, Deck (2*n) (64*z) p → Segment (retip B T (F.js p)) X T)
    (hx : Inside X x) :
    Scalar (2*n) (Deck (2*n) (64*z)) (fun p=>I (retip B T (F.js p)) x) := by
  have i := h x ⟨hx.1,by have :=hx.2;grind⟩
  have g := rampScalar ((Scalar.const x).sub (widthScalar F))
  exact Cells.same (fun p hp=>retipI (F.installed p hp).arm (q p hp)
      (F.installed p hp).fitted hx) (i.add ((Scalar.const (T-1024*B)).mul g))

#print axioms widthScalar
#print axioms retipScalar
end Optical.Taper.End
