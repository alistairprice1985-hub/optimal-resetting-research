import FixedShortGeometry

/-! The contrast allowance pays for both physical terminal densities. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t a b c d e h u v w A B D E K L X L₁ L₂ : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {n : Nat} {E₀ : R → R} {rev : Bool}

namespace ShortCost

theorem price (xp : 0<X) (ep : 0<E) (bc : 0<b*c)
    (eq : 10^14*e₀=E) (link : X*q=E)
    (b₁ : 0<κ₁) (b₂ : 0<κ₂)
    (u : b*c*κ₁≤2*q) (v : b*c*κ₂≤1) (cap : q^2*X≤1)
    (size : B*E^2=64*10^96*(n:R)^4)
    (cost : 10^120*(n:R)^4≤K*(b*c)^2*X*E^2) :
    8192*B*κ₁^2≤K ∧ 8192*q*B*κ₂^2≤e₀*K := by
  have l := mul_pos (power_pos bc 2) xp
  have j := power_pos ep 2
  have big := sq_nonneg (a:=(n:R)^2)
  have nn : 0≤B*E^2 := by grind
  have u₁ := DiskProof.powWeak (le_of_lt (mul_pos bc b₁)) u 2
  have u₂ := DiskProof.powWeak (le_of_lt (mul_pos bc b₂)) v 2
  rw [Semiring.one_pow] at u₂
  constructor
  · have z := mul_le_mul_of_nonneg_right u₁ (le_of_lt xp)
    have m := mul_le_mul_of_nonneg_left (show (b*c*κ₁)^2*X≤4 by grind) nn
    apply (mul_le_mul_iff_of_pos_right (mul_pos l j)).mp
    grind
  have m := mul_le_mul_of_nonneg_left u₂ nn
  have p : 0<10^14*((b*c)^2*X)*E := mul_pos (mul_pos (by grind) l) ep
  apply (mul_le_mul_iff_of_pos_right p).mp
  rw [show 8192*q*B*κ₂^2*(10^14*((b*c)^2*X)*E)=
      8192*10^14*B*(b*c*κ₂)^2*E*(X*q) by grind,link,
    show e₀*K*(10^14*((b*c)^2*X)*E)=K*(b*c)^2*X*E*(10^14*e₀) by grind,eq]
  grind

theorem width (exp : Switch.BM.Exponential E₀) (w : 10^6*s=e₀)
    (e : e₀≤1) (sp : 0<s) (p : 80≤B) :
    16≤B*(E₀ (-2*s))^2 ∧ 128*(E₀ (2*s)-1)≤e₀ := by
  have z : E₀ (2*s)*E₀ (-2*s)=1 := by
    rw [←exp.add,show 2*s+ -2*s=0 by grind,exp.zero]
  have q := exp.lower (-2*s)
  have m := mul_le_mul_of_nonneg_left q (le_of_lt (exp.pos (2*s)))
  have j := mul_le_mul_of_nonneg_left (show 1≤2*E₀ (-2*s) by grind) (le_of_lt (exp.pos (2*s)))
  have u := mul_le_mul_of_nonneg_right (show E₀ (2*s)≤2 by grind) (le_of_lt sp)
  have t := DiskProof.powWeak (zero_le_one (R:=R)) (show 1≤2*E₀ (-2*s) by grind) 2
  rw [Semiring.one_pow] at t
  have l := mul_le_mul_of_nonneg_right p (sq_nonneg (a:=E₀ (-2*s)))
  grind

theorem depth (f : Growth n 1 s₀ D d₀ t h B₀) (eq : 10^14*e₀=E)
    (cost : B*e₀^2=B₀) (bp : 0<B) (ep : 0<e₀) (e : e₀≤1)
    (w : 10^6*s=e₀) :
    B*E^2=64*10^96*(n:R)^4 ∧ 80≤B ∧ 120*(n:R)*(e₀*d₀)≤s := by
  have k := f.cost
  rw [Semiring.one_pow,Semiring.mul_one] at k
  have l := DiskProof.powWeak (le_of_lt ep) e 2
  rw [Semiring.one_pow] at l
  have upper := mul_le_mul_of_nonneg_left l (le_of_lt bp)
  have v := f.large.2.1
  have y := f.broad
  have h : 8*(10^12*(n:R)*d₀)=1 := by rw [f.length,f.span]
  have z := congrArg (fun t => e₀*t) h
  dsimp only at z
  rw [←eq]
  grind

end ShortCost
end Optical.Taper.Fixed
