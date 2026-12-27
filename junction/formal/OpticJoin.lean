import OpticArm
import OpticMass
import LatticeGrid
import TaperSize
import TaperCoeff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
namespace Optical.Join
open Optical.Taper Optical.Lattice
open Short.RI Short.Vol
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y z w r h l L B X K D ε γ : R}
variable {n k j i m N : Nat} {p q : Nat → R} {E : R → R} {u v U V : C R}
structure Grid (E : R → R) (n : Nat) (z d s L ε : R) where
  k : Nat
  N : Nat
  h : R
  a : R
  hn : 0<n
  zp : 0<z
  d1 : d≤1
  sp : 0<s
  ep : 0<ε
  kp : 0<k
  span : (k:R)*(h*d)=s
  setup : Ready E a h d 1 L (2*(384*z*(n:R)^2)) ε (2*n+1) n N
  tiny : 17408*(2*(384*z*(n:R)^2))≤1

structure Family (G : Grid E n z d s L ε) (D X B K : R) where
  js : (Nat → R) → List (Tile R)
  installed : ∀ p,Deck (2*n) (64*z) p →
    Installed (synth G.a (mask d p) (2*n+1)) G.N D (E (-2*(G.h*d))) (E (2*(G.h*d))) G.k B X K (js p)
  solver : ∀ p,∀ hp : Deck (2*n) (64*z) p, Solver (installed p hp).arm

variable {G : Grid E n z d s L ε}
noncomputable def Family.Y (F : Family G D X B K) (p : Nat → R) (r : R) : R := by
  classical
  exact if hp : Deck (2*n) (64*z) p then r*(F.solver p hp).model.rho r else 0

theorem Family.Yeq (F : Family G D X B K) (hp : Deck (2*n) (64*z) p) (r : R) :
    F.Y p r=r*(F.solver p hp).model.rho r := by
  classical
  unfold Y; exact dif_pos hp
theorem Family.mass (F : Family G D X B K) (hp : Deck (2*n) (64*z) p) :
    1024*B≤(F.installed p hp).arm.mass := (F.installed p hp).mass
end Optical.Join
