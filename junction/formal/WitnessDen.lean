import WitnessScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

open Moments
variable {m g : Table R}

def den (m : Table R) : Table R
  | 0 => fun x => 1+x*m 0 x
  | i+1 => fun x => x*m (i+1) x-m i x

theorem denLadder (d : Ladder m N) : Ladder (den m) N := by
  intro i hi
  cases i with
  | zero =>
    apply ((Der.const 1).add (Der.id.mul (d 0 hi))).eq
    intro x
    rw [den,Semiring.natCast_one]
    grind
  | succ i =>
    apply ((Der.id.mul (d (i+1) hi)).sub (d i (by omega))).eq
    intro x
    rw [den,Semiring.natCast_succ (i+1)]
    grind

theorem denEq (d : Ladder m N) (g' : Ladder g N) (r : Renewal m g) (p : 0<s)
    (i : Nat) (l : i≤N) :
    conv (scaled s 1 (den m)) (scaled s s g) i = scaled s s m i := by
  have e : ∀ x, 0 < x → den m 0 x*g 0 x=m 0 x := by
    intro x v
    rw [den]
    have := r x v
    grind
  rw [convPrim (denLadder d) g' d p e _ _ _ l,Semiring.one_mul]

theorem denCoeff (s : R) (m : Table R) (i : Nat) :
    scaled s 1 (den m) (i+1)=scaled s s m (i+1)-4*scaled s s m i := by
  unfold scaled
  rw [den,Semiring.pow_succ]
  grind

def weight (B v t : R) : SeqR R
  | 0 => B+4*v
  | i+1 => 9*B*t^(i+1)

theorem wtSum (b : 0≤B) (s : 128*B≤1) (v1 : 0≤v) (v2 : 8*v≤1)
    (p : 0<t) (e : 2*t=1) (n : Nat) :
    0≤partialSum (weight B v t) n ∧ 4*partialSum (weight B v t) n+1 ≤ 4*(1+v) := by
  cases n with
  | zero => rw [partialSum]; grind
  | succ n =>
    have h : (fun i => weight B v t (i+1))=(fun i => (9*B*t)*t^i) := by
      funext i
      rw [weight,Semiring.pow_succ]
      grind
    rw [split,h,weight,Count.sum_scale]
    obtain ⟨u,l⟩ := geom (le_of_lt p) (by grind) n
    have z := mul_nonneg b u
    have w := mul_le_mul_of_nonneg_left l b
    rw [show 9*B*t=9*B*(2*t)*(2:R)⁻¹ by
      have := Field.mul_inv_cancel (show (2:R)≠0 by grind); grind,e]
    have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
    grind

theorem denStable (b : 0≤B) (l : 128*B≤1) (v1 : 0≤scaled s s m 0)
    (v2 : 8*scaled s s m 0≤1) (p : 0<t) (e : 2*t=1)
    (w : ∀ i, i<N → Abs (scaled s s m (i+1)) (B*t^i)) :
    Stable (scaled s 1 (den m)) N := by
  have a : scaled s 1 (den m) 0=1+scaled s s m 0 := by
    rw [scaledZero,scaledZero,den,Semiring.one_mul]
  refine ⟨by grind,weight B (scaled s s m 0) t,?_,?_⟩
  · intro i hi
    rw [denCoeff]
    cases i with
    | zero =>
      have k := w 0 hi
      rw [Semiring.pow_zero,Semiring.mul_one] at k
      exact k.sub ((Abs.ofNonneg v1 (le_refl _)).scale (by grind))
    | succ i =>
      have k := (w (i+1) hi).sub ((w i (by omega)).scale (show (0:R)≤4 by grind))
      exact k.rewrite rfl (by
        rw [weight,Semiring.pow_succ]
        have := congrArg (fun y => B*t^i*y) e
        dsimp only at this
        grind)
  intro n _
  rw [a]
  exact wtSum b l v1 v2 p e n

#print axioms denStable

end Witness
