import RipplePlan

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {D₀ : Nat → R} {v₀ : Nat → R → R} {hc : CompleteUnit R}
open Brouwer

variable {f₀ g₀ : R → R}

namespace Plan
variable (p : Plan M u B b α D₀ n k)
include p

variable (e₀ : Exponential E) (j₀ : Installed E D₀ n v₀)
include e₀ j₀

theorem mixLap (θ : Nat → R) (hc : CompleteUnit R) (l : 2*b≤L) (h : 0<z) (m : Nat) :
    lap E L z (mix v₀ θ m)=blend E D₀ θ n m z := by
  have y : 0≤L := by have := p.depth;grind
  induction m with
  | zero =>
    rw [show mix v₀ θ 0=(fun _ => 0) by funext;rfl]
    unfold blend lap
    rw [show (fun x => (0:R)*test E z x)=(fun _=>0) by funext;grind,
      zeroPrim hc (endpoint y),Moments.partialSum];grind
  | succ m ih =>
    have c := (j₀ m).bv L
    have d := ofBV (mixBV (fun i => (j₀ i).bv L) θ m)
    have i := mul_le_mul_of_nonneg_left (p.descend (Nat.zero_le m))
      (le_of_lt (span_pos R (4*2^n)))
    have g := (j₀ m).transform L z (le_trans i (le_trans p.extent l)) h
    rw [show mix v₀ θ (m+1)=(fun x => mix v₀ θ m x+θ m*v₀ m x) by funext; rfl,
      lapAdd hc e₀ h y d ((ofBV c).scale _),lapScale hc e₀ h y (ofBV c),g,ih]
    rfl

theorem unitLap (θ : Nat → R) (hc : CompleteUnit R) (l : 2*b≤L) (h : 0<ξ) :
    -(1024*α)*blend E D₀ θ n k (2*ξ)=
       ξ*I (fun x => perturb α v₀ θ k x*E (-(2*ξ*x))) L := by
  have y : 0≤L := by have := p.depth;grind
  have t : 0<2*ξ := by grind
  have d := ofBV (mixBV (fun i => (j₀ i).bv L) θ k)
  have v := lapScale hc e₀ t y d (-(2048*α))
  rw [p.mixLap e₀ j₀ θ hc l t k] at v
  unfold lap test at v
  unfold perturb;grind

theorem read (l : 2*b≤L) (h : 0<ξ) (eq : ξ^2=B*r) (y : Brouwer.Box k θ)
    (v : Robust.Trace (profile B α v₀ θ k) L (2*B) r ρ f₀ g₀) :
    ∃ H, 0<H ∧ ξ*ρ=B*H ∧ r*ρ=ξ*H ∧
      (1-noise M α n)*(1-E (-(ξ*L)))≤H ∧
      1+ -(1024*α)*blend E D₀ θ n k (2*ξ)-8*noise M α n^2-2*E (-(ξ*L))≤H ∧
      H≤1+ -(1024*α)*blend E D₀ θ n k (2*ξ)+8*noise M α n^2+2*E (-(ξ*L)) := by
  let H := B⁻¹*(ξ*ρ)
  have t : 0<H := mul_pos (inv_pos_iff.mpr p.bp) (mul_pos h v.positive)
  have i : ξ*ρ=B*H := by
    unfold H;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by have := p.bp;grind)];grind
  have j : r*ρ=ξ*H := by
    have q := congrArg (fun x => x*ρ) eq
    have s := congrArg (fun x => ξ*x) i
    apply le_antisymm <;>apply (mul_le_mul_iff_of_pos_left p.bp).mp <;>grind
  have hc := v.src.complete
  exact ⟨H,t,i,j,response e₀ v h p.bp eq (le_of_lt p.errpos) p.errcap (p.reg j₀ L θ)
    (fun x _ => p.bounded j₀ y x) (fun _ _ => rfl) j (p.unitLap e₀ j₀ θ hc l h)⟩

end Plan
end Ripple

