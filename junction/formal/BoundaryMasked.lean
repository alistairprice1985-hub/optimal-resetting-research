import BoundaryShell
import BoundaryReport
import SmoothMasked
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

open Lens DiskProof

theorem Shell.masked (F : Shell G₀ D X B K b mode) (q : Deck (2*n) (64*z) p)
    (o : 0≤c) (x : c≤1) (y : c*D=1) (l : 2≤d*L)
    (v : ε*2^(120*n)≤1) (t : 120*(n:R)*d≤s)
    (db : 32*d≤1) (bs : 80≤B*d^2) :
    Accuracy B d (b⁻¹*X) c (reserve n) (physical b (F.speed p)) (mask d p) (2*n+1) := by
  have a:=Lens.masked G₀.setup q G₀.zp G₀.d1 o x y l F.bp G₀.kp (F.base.installed p q)
    (le_of_lt G₀.ep) v (enoughCells G₀ t)
  have i:=F.left
  have u:=inv_pos_iff.mpr i
  have j:=F.right
  have m:=Field.mul_inv_cancel (show b≠0 by grind)
  have m':=Field.inv_mul_cancel (show b≠0 by grind)
  have w:=F.raw p q
  have h : Accuracy B d X (b*c) (tolerance n) (physical b⁻¹ (profile B (F.base.js p)))
      (mask d p) (2*n+1) := by
    apply stretchAccuracy w.complete i (show b*(b⁻¹*X)=X by rw [←Semiring.mul_assoc,m,Semiring.one_mul])
    rw [undo m];exact a
  have g:=smoothAccuracy w (F.seg p q) G₀.setup.dp db (show 0<B by have :=F.bp;grind)
    bs F.bound (F.close p q) (mul_nonneg (le_of_lt i) o)
    (show b*c≤1 by have :=mul_le_mul_of_nonneg_left x (le_of_lt i);grind) h
  have a₁ : Accuracy B d (b⁻¹*X) (b⁻¹*(b*c)) (tolerance n+ε)
      (physical b (F.speed p)) (mask d p) (2*n+1) := by
    apply stretchAccuracy w.complete u (rfl : b⁻¹*X=b⁻¹*X)
    rw [undo m'];exact g
  rw [←Semiring.mul_assoc,m',Semiring.one_mul] at a₁
  intro u z h P Q j l m
  exact le_trans (a₁ _ _ h _ _ j l m) (mul_le_mul_of_nonneg_right (pay G₀.ep v) (magNN z))

#print axioms Shell.masked
end Boundary

end Optical.Taper
