import FixedEndMaterial
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End.Material
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

variable (a₀ : Material G₀ κ ℓ B K e Δ T mode)

theorem shift (hp : Deck (2*n) (64*z) p)
    (sol : Solver (a₀.toBase.arm p hp))
    (hr : 0≤r) (hx : 1≤x) (j : x≤L) (eq : r*B=x^2-1) :
    r*sol.model.rho r-e*ε*(x-1)≤a₀.Y p r := by
  obtain ⟨w⟩ := solverExists (a₀.raw p hp)
  have s := a₀.setup
  have u := smoothReal w (a₀.solver p hp) hr (by grind : B*r=x^2-1)
    s.bp hx j a₀.bound (a₀.close p hp)
  rw [physicalResponse sol w s.kp rfl hr,←a₀.report hp] at u
  have k := mul_le_mul_of_nonneg_right s.scale
    (mul_nonneg (le_of_lt (mul_pos s.ep G₀.ep)) (show 0≤x-1 by grind))
  have z := congrArg (fun t=>t*(x-1)) (show e*ε=2*(e*ε/2) by grind)
  apply (mul_le_mul_iff_of_pos_left s.kp).mp
  grind (ematch := 0)

theorem high (hp : Deck (2*n) (64*z) p)
    (hx : 1≤x) (cut : 1≤e*x) (j : x≤L) (hr : 0≤r) (eq : r*B=x^2-1)
    (f : x*d*(1-y)=1+y) :
    (x-1)*(1+(1+y)*Taper.read p (2*n) y)-2*ε*(x-1)≤a₀.Y p r := by
  obtain ⟨v⟩ := solverExists (a₀.toBase.arm p hp)
  let w := a₀.toBase
  have lower := finiteHigh hp (G₀:=G₀) (a₀.family.installed p hp) (w.core hp)
    (w.room hp) w.stepPos w.setup.bp (by have := w.hi;have := w.setup.bp;grind)
    w.supply v hx cut j hr eq f
  have h := a₀.shift hp v hr hx j eq
  have b := mul_le_mul_of_nonneg_right a₀.setup.top
    (mul_nonneg (le_of_lt G₀.ep) (show 0≤x-1 by grind))
  grind (ematch := 0)

theorem mass (hp : Deck (2*n) (64*z) p) (hq : 1≤q)
    (large : 8192*q*B≤e*T) : 8*q*B*κ ≤ (a₀.seg p hp).mass := by
  let w := a₀.toBase
  have i := w.setup.kp
  have l := w.setup.scale
  have d := mul_le_mul_of_nonneg_right hq (show 0≤B by have := w.setup.bp;grind)
  have k := mul_le_mul_of_nonneg_right (show 1≤q*B by have :=w.setup.bp;grind)
    (le_of_lt i)
  have s := congrArg (fun x=>x*T) w.step
  have h : 64*q*B≤ (a₀.toBase.arm p hp).mass := le_trans (show 64*q*B≤Δ*T by grind) (w.mass hp)
  have m := mul_le_mul_of_nonneg_left h (le_of_lt i)
  have q₀ := physicalMass (a₀.toBase.arm p hp) (a₀.raw p hp) i rfl
  have j := a₀.close p hp ℓ ⟨le_of_lt (a₀.seg p hp).len,le_refl _⟩
  have t := le_trans j.2 a₀.small
  unfold Segment.mass at q₀ m ⊢
  grind (ematch := 0)

noncomputable def arm : EndArm G₀ κ ℓ B K e mode where
  kp := a₀.setup.kp
  ep := a₀.setup.ep
  e1 := a₀.setup.top
  speed := a₀.speed
  seg := a₀.seg
  solver := a₀.solver
  member := a₀.member
  Y := a₀.Y
  report := fun _ hp=>a₀.report hp
  scalar := fun _ hr=>a₀.scalar hr
  disk := fun _ hp=>a₀.disk hp
  high := fun _ hp _ _ _ i j k h z r=>a₀.high hp i j k h z r

#print axioms shift
#print axioms high
#print axioms mass
#print axioms arm
end Optical.Taper.End.Material
