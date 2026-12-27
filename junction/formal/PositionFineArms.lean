import PositionFineTail

/-! The real comparison is stable under the smoothing used to realize
the chosen class of densities. Only a one-sided error is needed here. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

open Correct.Barrier

def Forward (a₀ : EndArm G₀ κ ℓ B K e₀ mode) : Prop :=
  ∀ p, Deck (2*n) (64*z) p → ∀ x y r, 1≤x → 1≤x*d → x≤L → 0≤r →
    B*r=x^2-1 → x*d*(1-y)=1+y →
    a₀.Y p r-(x-1)*(1+(1+y)*Taper.read p (2*n) y) ≤ 100*x*precision n

theorem upShift (a₀ : End.Material G₀ κ ℓ B K e₀ Δ T mode)
    (hp : Deck (2*n) (64*z) p) (sol : Solver (a₀.toBase.arm p hp))
    (hr : 0≤r) (hx : 1≤x) (j : x≤L) (eq : B*r=x^2-1) :
    a₀.Y p r-e₀*ε*(x-1)≤r*sol.model.rho r := by
  obtain ⟨w⟩:=solverExists (a₀.raw p hp)
  have s:=a₀.setup
  have u:=smoothReal (a₀.solver p hp) w hr eq s.bp hx j a₀.bound
    (fun x hx => by have := a₀.close p hp x hx;grind)
  rw [physicalResponse sol w s.kp rfl hr,←a₀.report hp] at u
  have k:=mul_le_mul_of_nonneg_right s.scale
    (mul_nonneg (le_of_lt (mul_pos s.ep G₀.ep)) (show 0≤x-1 by grind))
  have z:=congrArg (fun t=>t*(x-1)) (show e₀*ε=2*(e₀*ε/2) by grind)
  apply (mul_le_mul_iff_of_pos_left s.kp).mp
  grind (ematch := 0)

theorem forward (a₀ : End.Material G₀ κ ℓ B K e₀ Δ T mode) : Forward a₀.arm := by
  intro p hp x y r hx i j hr eq f
  obtain ⟨v⟩:=solverExists (a₀.toBase.arm p hp)
  let w:=a₀.toBase
  have a:=raw hp (G₀:=G₀) (a₀.family.installed p hp) (w.core hp) (w.fits hp)
    w.last w.setup.tiny w.setup.cells v hr (by have :=w.setup.bp;grind) hx j eq f i
  have h:=upShift a₀ hp v hr hx j eq
  have b:=mul_le_mul_of_nonneg_right a₀.setup.top
    (mul_nonneg (le_of_lt G₀.ep) (show 0≤x-1 by grind))
  have :=mul_le_mul_of_nonneg_left (reserve w.setup.tiny) (show 0≤x by grind)
  have :=mul_nonneg (show 0≤x by grind) (le_of_lt (precisePos (R:=R) n))
  have :=G₀.ep
  change a₀.Y p r-_≤_
  grind (ematch := 0)

theorem mount (hc : CompleteUnit R) (a : EndSetup G₀ κ ℓ B e₀)
    (mode : Boundary.Design R) :
    (8192*B*κ^2≤K → ∃ F : ShortArm G₀ κ ℓ B K e₀ mode, Forward F.toEndArm) ∧
    (∀ q,1≤q → 8192*q*B*κ^2≤e₀*K →
      ∃ F : LongArm G₀ κ ℓ B K e₀ q mode, Forward F.toEndArm) := by
  constructor
  · intro h
    obtain ⟨T,Δ,t,r,c⟩:=a.allocate h
    obtain ⟨F⟩:=End.plant hc a t r c
    obtain ⟨V⟩:=End.materialize hc F mode
    exact ⟨V.short,forward V⟩
  intro q j h
  obtain ⟨T,Δ,t,r,c⟩:=a.allocate (a.sufficient j h)
  obtain ⟨F⟩:=End.plant hc a t r c
  obtain ⟨V⟩:=End.materialize hc F mode
  exact ⟨V.long j (a.largeSupply h r),forward V⟩

#print axioms mount

end Precise
end Optical.Taper.Fixed

