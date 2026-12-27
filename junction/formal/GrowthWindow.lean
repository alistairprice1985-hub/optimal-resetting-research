import GrowthData
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace Growth
variable (w₀ : Growth n H s D d t h B)
include w₀

theorem np : 0<(n:R) := by have := w₀.big; grind

theorem n_sq : (n:R)≤(n:R)^2 := by
  have := mul_le_mul_of_nonneg_left w₀.big (le_of_lt w₀.np); grind

theorem bounds : H≤H^2 ∧ H^2≤(n:R) := by
  have l := w₀.low
  have p := mul_le_mul_of_nonneg_right l (show 0≤H by grind)
  have q := mul_le_mul_of_nonneg_right l (sq_nonneg (a:=H))
  have := w₀.high; grind

theorem units : 8*10^12*(n:R)*d=H := by
  have := w₀.span; have := w₀.length; grind

theorem thin : 8*10^12*d≤1 := by
  apply (mul_le_mul_iff_of_pos_left w₀.np).mp
  have := w₀.bounds; have := w₀.units; grind

theorem tiny : 32*d≤1 := by have := w₀.thin; grind

theorem patch (v : Optical.Taper.patch y) : band d n y :=
  patch_band (by have := w₀.big; grind) w₀.tiny v

theorem tail2 : d^2*D≤h := by
  have j : (8*10^12*(n:R)*d)^2≤(n:R) := by rw [w₀.units];exact w₀.bounds.2
  have u : (8*10^12)^2*d^2*(n:R)≤1 := by
    apply (mul_le_mul_iff_of_pos_left w₀.np).mp; grind
  have := w₀.scale; rw [w₀.cutoff]; grind

theorem tail3 : d^3*D^2≤h := by
  have j : (8*10^12*(n:R)*d)^3≤(n:R) := by rw [w₀.units];exact w₀.high
  have u : (8*10^12)^3*d^3*(n:R)^2≤1 := by
    apply (mul_le_mul_iff_of_pos_left w₀.np).mp; grind
  have := w₀.scale; rw [w₀.cutoff]; grind

theorem right (a : band d n y) : 2*((lessY y)⁻¹+(n:R))≤D := by
  have j : 0<lessY y := by have := a.2.1; unfold lessY; grind
  have v := a.2.2.2
  have l : 2≤(1+10000*(n:R))*lessY y := by
    unfold plusY lessY at *; grind
  have u : 2*(lessY y)⁻¹≤1+10000*(n:R) := by
    apply (mul_le_mul_iff_of_pos_right j).mp
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show lessY y≠0 by grind)]
    grind
  rw [w₀.cutoff]; have := w₀.big; grind

theorem flip (a : band d n y) : 2*((plusY y)⁻¹+(n:R))≤D := by
  have j : 0<plusY y := by have := a.1; unfold plusY; grind
  have v := a.2.2.1
  have l : 2*d≤(1+d)*plusY y := by unfold plusY lessY at *; grind
  have u : 2*d*(plusY y)⁻¹≤1+d := by
    apply (mul_le_mul_iff_of_pos_right j).mp
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show plusY y≠0 by grind)]; grind
  apply (mul_le_mul_iff_of_pos_left w₀.dp).mp
  rw [w₀.cutoff]
  have := w₀.units; have := w₀.low; have := w₀.tiny; grind

theorem window (rad : 0≤δ) (sm : 4*δ*(n:R)≤1) :
    Window (band d n) δ n D d t h := by
  have m := w₀.big
  have h₀ := w₀.scale
  have p := w₀.thin
  have D₀ := w₀.cutoff
  have t₀ := w₀.price
  have := mul_le_mul_of_nonneg_left m rad
  exact ⟨sm,rad,by grind,w₀.dp,by grind,w₀.tp,w₀.hp,by grind,by grind,
    by rw [D₀]; grind, by grind,w₀.tail2,w₀.tail3,
    fun _ a => ⟨a.1,a.2.1,le_of_lt a.2.2.1⟩,fun _ a => w₀.right a,
    fun _ a => w₀.flip a,by grind⟩

#print axioms window
end Growth
end Optical.Taper
