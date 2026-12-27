import HorizonEstimate
import SkylineDef
import PrismSigns
import NimbusFinal
import VaporFinal
import WitnessBackground
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω ν ψ β : Nat → R} {s K M δ x y a b X Y : R} {U V : R → YLow.Jet R}
  {A B D G Q P₀ S₀ V₀ W₀ : Map R} {n i j N k : Nat} {m F : Table R} {u z : C R}
open Backdrop
structure Cloud (δ : R) (N : Nat) (A : Map R) (a : R) : Prop where
  germ : ∀ z, mag z≤288*δ → ∀ j,Germ j A z
  size : ∀ z, mag z≤288*δ → mag (A z)≤2^N*a

namespace Cloud
theorem ofSky (p : Sky δ A) : Cloud δ 64 A (A (real (32*δ))).re :=
  ⟨fun z _ j => p.germ z j,p.size⟩
theorem relax (p : Cloud δ i A a) (q : i≤N) (t : 0≤a) : Cloud δ N A a :=
  ⟨p.germ,fun z l => le_trans (p.size z l)
    (mul_le_mul_of_nonneg_right (High.pow_mono (by grind) q) t)⟩
theorem mul (p : Cloud δ i A a) (q : Cloud δ j B b) :
    Cloud δ (i+j) (fun z => A z*B z) (a*b) := by
  refine ⟨fun z l t => (p.germ z l t).mul (q.germ z l t),?_⟩
  intro z l
  rw [Semiring.pow_add]
  have := nimbusMul (p.size z l) (q.size z l)
  grind
theorem add (p : Cloud δ i A a) (q : Cloud δ i B b) :
    Cloud δ i (fun z => A z+B z) (a+b) := by
  refine ⟨fun z l t => (p.germ z l t).add (q.germ z l t),?_⟩
  intro z l
  have := p.size z l
  have := q.size z l
  exact le_trans (magAdd _ _) (by grind)
theorem scale (p : Cloud δ i A a) (g : ∀ z,mag z≤288*δ → ∀ j,Germ j Q z)
    (t : ∀ z,mag z≤288*δ → mag (Q z)≤2^j) :
    Cloud δ (j+i) (fun z => Q z*A z) a := by
  refine ⟨fun z l k => (g z l k).mul (p.germ z l k),?_⟩
  intro z l
  rw [Semiring.pow_add,Semiring.mul_assoc]
  exact nimbusMul (t z l) (p.size z l)
theorem coordinate (h : 0<δ) : Cloud δ 4 (fun z => z) (32*δ) :=
  ⟨fun _ _ _ => Germ.id,by intro z l;grind⟩
end Cloud

theorem poleNN (p : Pool μ ω s K U) (hs : 0≤s) (hp : 0<x) :
    0≤K⁻¹*(U (K⁻¹*x)).v :=
  partials (fun i => p.positive hs i (le_of_lt hp)) (p.stopped hs hp) 0

#print axioms Cloud.mul
end Prism.Horizon
