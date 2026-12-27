import BackdropPool
import ArborInverse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}

def single (m w : R) : Table R := fun j t => w*((m+t)⁻¹)^(j+1)

def chunk (μ ω : Nat → R) (n : Nat) : Table R :=
  fun j t => Moments.partialSum (fun i => single (μ i) (ω i) j t) n

theorem singleLadder (h : 0<x) (w : R) (N : Nat) : Moments.Ladder (single x w) N := by
  have d := Arbor.reciprocal ((Moments.Der.const x).add Moments.Der.id)
    (fun _ l => by grind)
  intro j hj
  clear hj
  induction j with
  | zero =>
    apply Prism.derOf ((Moments.Der.const w).mul d)
    · intro t _; unfold single; rw [Semiring.pow_succ,Semiring.pow_zero]; grind
    intro t _
    simp only [single,Semiring.pow_succ,Semiring.pow_zero,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ j ih =>
    have i := ih
    apply Prism.derOf (i.mul d)
    · intro t _
      unfold single; rw [Semiring.pow_succ]; grind
    intro t _
    simp only [single,Semiring.pow_succ,Semiring.natCast_succ]
    grind

theorem chunkLadder (p : ∀ i, 0<μ i) (n N : Nat) : Moments.Ladder (chunk μ ω n) N := by
  intro j l
  apply (derSum (k:=n) (f:=fun i => single (μ i) (ω i) j)
    (g:=fun i x => -((j+1:Nat):R)*single (μ i) (ω i) (j+1) x)
    (fun i _ => singleLadder (p _) _ N _ l)).eq
  intro x
  unfold chunk
  exact Count.sum_scale _ _ _

theorem chunkZero (μ ω : Nat → R) (n : Nat) (t : R) :
    chunk μ ω n 0 t=Moments.partialSum (Pole.freq μ ω t) n := by
  unfold chunk
  rw [show (fun i => single (μ i) (ω i) 0 t)=Pole.freq μ ω t by
    funext i; unfold Pole.freq single; rw [Semiring.pow_succ,Semiring.pow_zero]; grind]

theorem chunkCost (p : Pool μ ω s K U) (h : 0<s) (n j : Nat) :
    0≤chunk μ ω n j s ∧ s^j*chunk μ ω n j s≤chunk μ ω n 0 s := by
  have e (i : Nat) : single (μ i) (ω i) j s=
      Pole.freq μ ω s i*((μ i+s)⁻¹)^j := by
    unfold single Pole.freq; rw [Semiring.pow_succ]; grind
  rw [chunkZero]
  unfold chunk
  constructor
  · apply Count.sum_nn
    intro i _
    rw [e]
    exact mul_nonneg (p.mid _) (High.pow_nn (le_of_lt (inv_pos_iff.mpr (by have := p.pos i; grind))) _)
  rw [←Count.sum_scale]
  apply Count.sum_mono
  intro i _
  rw [e]
  have m : 0<μ i+s := by have := p.pos i; grind
  have z := le_of_lt (inv_pos_iff.mpr m)
  have b := mul_nonneg (le_of_lt (p.pos i)) z
  have y := Field.mul_inv_cancel (a:=μ i+s) (by grind)
  have w := powWeak (mul_nonneg (le_of_lt h) z) (by grind : s*(μ i+s)⁻¹≤1) j
  rw [Moments.pow_mul_base,Semiring.one_pow] at w
  have := mul_le_mul_of_nonneg_left w (p.mid i)
  grind

#print axioms chunkLadder
end Backdrop
end Prism
