import RippleMix
import RippleResponse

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

def weight (R : Type) [Field R] (n : Nat) := (32:R)^(4*2^n:Nat)
def size (R : Type) [Field R] (n : Nat) := span R (4*2^n)
def noise (M α : R) (n : Nat) := 4096*α*M*size R n*weight R n

structure Plan (M u B b α : R) (D : Nat → R) (n k : Nat) : Prop extends Grid M u D n where
  ap : 0<α
  tiny : 1024*α≤1
  error : 64*noise M α n^2≤α
  dense : 2≤B
  depth : 0<b
  start : 2*D 0≤α*b
  extent : size R n*D 0≤2*b
  stop : 1≤B*α*(2*D k)^2

def Installed (E : R → R) (D : Nat → R) (n : Nat) (v : Nat → R → R) :=
  ∀ i, Block E (fun t => wave n (t-E (-1))^2) (v i) (D i) (weight R n) (4*2^n)

noncomputable def perturb (α : R) (v : Nat → R → R) (θ : Nat → R) (k : Nat) :=
  fun x => -(2048*α)*mix v θ k x

noncomputable def profile (B α : R) (v : Nat → R → R) (θ : Nat → R) (k : Nat) :=
  fun x => B*(1+perturb α v θ k x)

namespace Plan
variable (p : Plan M u B b α D₀ n k)
include p

theorem setup (hc : CompleteUnit R) (e₀ : Exponential E) :
    ∃ v, Installed E D₀ n v := by
  have f (i : Nat) := synth hc e₀ (p.pos i) (recipe e₀ n)
  exact ⟨fun i => Classical.choose (f i),fun i => Classical.choose_spec (f i)⟩

theorem bp : 0<B := by have := p.dense;grind
theorem errpos : 0<noise M α n :=
  mul_pos (mul_pos (mul_pos (mul_pos (by grind) p.ap) p.mp) (span_pos _ _)) (power_pos (by grind) _)

theorem errcap : 16*noise M α n≤1 := by
  have := p.tiny
  have := p.error
  apply Bridge.sq_le zero_le_one;grind

variable (j₀ : Installed E D₀ n v₀)
include j₀

theorem reg (L : R) (θ : Nat → R) : Reg L (perturb α v₀ θ k) :=
  ofBV (scaleBV _ (mixBV (fun i => (j₀ i).bv L) θ k))

theorem bounded (l : Brouwer.Box k θ) (x : R) :
    -noise M α n≤perturb α v₀ θ k x ∧ perturb α v₀ θ k x≤noise M α n := by
  have h := p.mixBound j₀ (le_of_lt (power_pos (by grind) _))
    (θ:=θ) (k:=k) (d:=1) (fun i hi => by have := l.2 _ hi;grind) zero_le_one x
  have := mul_le_mul_of_nonneg_left h.1 (le_of_lt p.ap)
  have := mul_le_mul_of_nonneg_left h.2 (le_of_lt p.ap)
  unfold perturb noise size;grind

theorem segment (hc : CompleteUnit R) (l : Brouwer.Box k θ) (y : 0<L) :
    Segment (profile B α v₀ θ k) L (2*B) := by
  have r : Reg L (profile B α v₀ θ k) :=
    ((regularC 1).add (p.reg j₀ L θ)).scale B
  have q (x : R) : 1≤profile B α v₀ θ k x ∧ profile B α v₀ θ k x≤2*B := by
    have := p.bounded j₀ l x
    have := p.errcap
    have := mul_le_mul_of_nonneg_left (show 1≤2*(1+perturb α v₀ θ k x) by grind) (le_of_lt p.bp)
    have := mul_le_mul_of_nonneg_left (show 1+perturb α v₀ θ k x≤2 by grind) (le_of_lt p.bp)
    have := p.dense;unfold profile;grind
  exact ⟨hc,y,⟨r,fun x _ => (q x).1⟩,fun x _ => (q x).2⟩

theorem lipschitz (h : Near k d θ φ) (a : 0≤d) (x : R) :
    profile B α v₀ θ k x-profile B α v₀ φ k x≤2*B*d := by
  have l := p.mixBound j₀ (le_of_lt (power_pos (by grind) _)) (θ:=fun i=>θ i-φ i) (k:=k) h a x
  rw [←mixSub] at l
  have u := mul_le_mul_of_nonneg_left l.1 (le_of_lt p.ap)
  have y := mul_le_mul_of_nonneg_right p.errcap a
  unfold noise size at y
  have t : perturb α v₀ θ k x-perturb α v₀ φ k x≤2*d := by
    unfold perturb;grind
  have := mul_le_mul_of_nonneg_left t (le_of_lt p.bp)
  unfold profile;grind

end Plan
end Ripple

