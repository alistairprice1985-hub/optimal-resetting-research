import RobustTrace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}

namespace Trace
variable (p : Trace w L K r ρ f g)
include p

/-- Retain a single constant-density interval where the test profile
    is at least its tangent from the left. -/
theorem bottom (dp : 0<D) (fit : 2*D≤L) (small : K*r*D^2≤1)
    (high : ∀ x, D≤x → x≤2*D → w x=K) : K*D≤3*ρ := by
  have j : Inside L (2*D) := ⟨by grind,fit⟩
  have a := p.dG.increment p.src.complete (le_of_lt dp) (show D≤2*D by grind) fit
    (x:=-K) (y:=-(K*f (2*D))) (by
      intro x l u
      have v : Inside L x := ⟨by grind,by grind⟩
      have := mul_le_mul_of_nonneg_left (p.cap v) (le_of_lt p.src.bound)
      have := mul_le_mul_of_nonneg_left (p.downF v.1 u fit) (le_of_lt p.src.bound)
      rw [high x l u]; grind)
  have b₀ := p.downG (le_refl _) (le_of_lt dp) (show D≤L by grind)
  rw [p.g0] at b₀
  have := p.gg _ j
  have := mul_le_mul_of_nonneg_left (p.fRange j).2 (le_of_lt (mul_pos p.src.bound dp))
  have := mul_le_mul_of_nonneg_right small (le_of_lt p.positive)
  grind

/-- At a full trough the flux is bounded by mass to the left plus the
    reciprocal of the test length times the rate. -/
theorem top (u₀ : 0<u) (n₀ : 5≤N) (fit : N*u≤L)
    (cal : 4*K*r*N*u^2=1)
    (low : ∀ x, 5*u≤x → x≤N*u → N*w x=K) : ρ≤10*K*u := by
  have l : 5*u≤N*u := mul_le_mul_of_nonneg_right n₀ (le_of_lt u₀)
  have j : Inside L (N*u) := ⟨by grind,fit⟩
  have k : 0<N := by grind
  have a := p.gRange (le_refl _) (show 0≤5*u by grind) (le_trans l fit)
    (fun x i h => p.src.upper x ⟨i,le_trans h (le_trans l fit)⟩)
  rw [p.g0] at a
  have c₀ : g (5*u)-g (N*u)≤K*u := by
    have z := p.gRange (show 0≤5*u by grind) l fit (C:=w (5*u))
      (fun x i h => (mul_le_mul_iff_of_pos_left k).mp
        (by rw [low x i h,low _ (le_refl _) l];exact le_refl _))
    have y := mul_le_mul_of_nonneg_left z (le_of_lt k)
    apply (mul_le_mul_iff_of_pos_left k).mp
    have := congrArg (fun t:R => (N*u-5*u)*t) (low _ (le_refl _) l)
    have := mul_pos p.src.bound u₀; grind
  have b₀ : g (N*u)≤4*K*u := by
    have v := (p.fRange j).1
    have z := mul_le_mul_of_nonneg_left (show N*u*r*g (N*u)≤1 by
      have := p.ff _ j; grind) (le_of_lt (mul_pos p.src.bound u₀))
    have := congrArg (fun t:R => t*g (N*u)) cal; grind
  grind

theorem stability (t₀ : Trace U L K r σ F G) (δ₀ : 0≤δ)
    (gap : ∀ x, Inside L x → w x-U x≤δ) : ρ-σ≤L*δ := by
  have hc := p.src.complete
  have h := (p.dF.product t₀.dG hc).minus (t₀.dF.product p.dG hc) hc
  have y := rise hc ((Pr.affine hc L 0 δ).minus h hc)
    (le_refl _) (le_of_lt p.src.len) (le_refl _) (by
      intro x i j
      have z : Inside L x := ⟨i,j⟩
      have a := p.ff x z
      have b := t₀.ff x z
      have v := mul_le_mul_of_nonneg_right (gap _ z) (mul_nonneg a b)
      have t := mul_le_mul_of_nonneg_right (p.cap z) b
      have := mul_le_mul_of_nonneg_left (show f x*F x≤1 by have := t₀.cap z;grind) δ₀
      unfold flux; grind)
  rw [p.f0,p.g0,t₀.f0,t₀.g0,p.gL,t₀.gL] at y
  grind
#print axioms bottom
#print axioms top
#print axioms stability
end Trace
end Robust
