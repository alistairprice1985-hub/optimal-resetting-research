import FixedTaperData

/-! Keep the base band in y while changing the physical frequency scale.
The new left threshold in x is exactly 1/e₀. -/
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

namespace Setup
variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem aBounds : 1≤a ∧ a≤2 := by
  have := u₀.gp
  have := u₀.unit
  have := u₀.sum
  grind

theorem mult : 0<b*a*g :=
  mul_pos (mul_pos u₀.bp (lt_of_lt_of_le zero_lt_one u₀.aBounds.1)) u₀.gp

theorem dp : 0<d := by rw [u₀.freq];exact mul_pos u₀.ep u₀.growth.dp

theorem sp : 0<s :=
  lt_of_lt_of_le (mul_pos (by have := u₀.growth.big;grind) u₀.dp) u₀.span

theorem small : d≤d₀ := by
  rw [u₀.freq]
  have := mul_le_mul_of_nonneg_right u₀.cap (le_of_lt u₀.growth.dp)
  grind

theorem tiny : 32*d≤1 := by have := u₀.small;have := u₀.growth.tiny;grind

theorem depth : B*d^2=B₀*d₀^2 := by
  rw [u₀.freq,←u₀.cost];grind

theorem energy : B*t*d^2=1 := by
  rw [show B*t*d^2=t*(B*d^2) by grind,u₀.depth]
  have :=u₀.growth.energy;grind

theorem base : 1≤B := by
  have v : 0<e₀^2 := power_pos u₀.ep _
  apply (mul_le_mul_iff_of_pos_right v).mp
  rw [u₀.cost,Semiring.one_mul]
  have l:=u₀.growth.large.1
  have q:=DiskProof.powWeak (le_of_lt u₀.ep) u₀.cap 2
  rw [Semiring.one_pow] at q
  exact le_trans q l

theorem height : 80≤B*d^2 := by rw [u₀.depth];exact u₀.growth.large.2.1

theorem shrink (rad : 0≤δ) (sm : 4*δ*(n:R)≤1) :
    Window (band d₀ n) δ n D d t h := by
  have w := u₀.growth.window rad sm
  have dr := u₀.small
  have z : 0≤D := by have :=w.size;grind
  exact ⟨sm,rad,w.width,u₀.dp,le_trans dr w.tiny,w.price,w.hn,w.cap,w.size,w.frequency,
    le_trans dr w.tilt,
    le_trans (mul_le_mul_of_nonneg_right (DiskProof.powWeak (le_of_lt u₀.dp) dr 2) z) w.tail,
    le_trans (mul_le_mul_of_nonneg_right (DiskProof.powWeak (le_of_lt u₀.dp) dr 3)
      (sq_nonneg (a:=D))) w.rare,
    fun y v => ⟨v.1,v.2.1,le_trans
      (mul_le_mul_of_nonneg_right dr (le_of_lt (w.side v).2)) (le_of_lt v.2.2.1)⟩,
    w.right,w.flip,w.ample⟩

theorem bandIn (v : band d₀ n y) : band d n y := by
  have dy : 0≤lessY y := by have :=v.2.1;unfold lessY;grind
  exact ⟨v.1,v.2.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right u₀.small dy)
    v.2.2.1,v.2.2.2⟩

theorem left (v : band d₀ n y) (o : Axis d y x) : 1<e₀*x := by
  have p := mul_pos u₀.growth.dp o.right
  apply (mul_lt_mul_iff_of_pos_right p).mp
  rw [Semiring.one_mul,show e₀*x*(d₀*lessY y)=x*(d*lessY y) by rw [u₀.freq];grind,
    o.split]
  exact v.2.2.1

theorem bandOut (o : Axis d y x) (w : 1<e₀*x) (v : d*x≤10000*(n:R)) :
    band d₀ n y := by
  have h := (o.bandIff (n:=n)).mpr v
  have z := mul_lt_mul_of_pos_right w (mul_pos u₀.growth.dp o.right)
  rw [Semiring.one_mul,show e₀*x*(d₀*lessY y)=x*(d*lessY y) by rw [u₀.freq];grind,
    o.split] at z
  exact ⟨h.1,h.2.1,z,h.2.2.2⟩

theorem nodes (v : Nodes (band d n) δ τ n) : Nodes (band d₀ n) δ τ n :=
  ⟨v.left,v.small,fun i j => ⟨u₀.growth.patch ((patchNodes u₀.growth.dim v).inside _ j).1,
    (v.inside i j).2⟩⟩

end Setup
end Optical.Taper.Fixed
