import WitnessStable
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
variable {f g h : Table R} {u v' : SeqR R}

/-- Coefficients at s using t=s-4s z as local coordinate. -/
def scaled (s c : R) (g : Table R) : SeqR R := fun i => c*(4*s)^i*g i s

theorem scaledZero (s c : R) (g : Table R) : scaled s c g 0=c*g 0 s := by
  unfold scaled
  rw [Semiring.pow_zero,Semiring.mul_one]

theorem scaledProduct (s a b : R) (f g : Table R) :
    conv (scaled s a f) (scaled s b g) = scaled s (a*b) (convolution f g) := by
  funext n
  unfold conv scaled convolution
  rw [←Count.sum_scale]
  apply sumEqual
  intro i hi
  have e : (4*s)^n=(4*s)^i*(4*s)^(n-i) := by
    rw [← Semiring.pow_add,show i+(n-i)=n by omega]
  rw [e]
  grind

theorem multiply (d : Ladder f n) (e : Ladder g n) : Ladder (convolution f g) n :=
  fun _ hi => convolution_der d e hi

theorem scaledEq (d : Ladder f n) (e : Ladder g n) (p : 0<s)
    (v : ∀ x, 0<x → f 0 x=g 0 x) (c : R) (i : Nat) (l : i≤n) :
    scaled s c f i=scaled s c g i := by
  unfold scaled
  rw [d.unique e v i l s p]

theorem convZero (f g : Table R) (x : R) : convolution f g 0 x=f 0 x*g 0 x := by
  simp only [convolution,partialSum,Nat.sub_zero]
  grind

theorem motion (d : Ladder f (n+1)) : Ladder (Count.velocity f) n := by
  intro i hi
  apply ((Der.const ((i+1:Nat):R)).mul (d (i+1) (by omega))).eq
  intro y
  unfold Count.velocity
  grind

theorem velocity (f : Table R) (s c : R) (i : Nat) :
    scaled s (4*s*c) (Count.velocity f) i =
      ((i+1:Nat):R)*scaled s c f (i+1) := by
  unfold scaled Count.velocity
  rw [Semiring.pow_succ]
  grind

theorem castOne (i : Nat) : (1:R) ≤ ((i+1:Nat):R) := by
  rw [Semiring.natCast_succ]
  have := cast_nn (R:=R) i
  grind

theorem primitive (v : Abs (scaled s c f 0) B)
    (u : Small (scaled s (4*s*c) (Count.velocity f)) N B) :
    Small (scaled s c f) (N+1) B := by
  intro i hi
  cases i with
  | zero => exact v
  | succ i =>
    have t := u i (by omega)
    rw [velocity] at t
    exact t.relax (castOne _)

theorem convPrim (a : Ladder f N) (b : Ladder g N) (d : Ladder h N) (hs : 0<s)
    (e : ∀ x, 0<x → f 0 x*g 0 x=h 0 x) (α β : R) (i : Nat) (l : i≤N) :
    conv (scaled s α f) (scaled s β g) i=scaled s (α*β) h i := by
  rw [scaledProduct]
  exact scaledEq (multiply a b) d hs (fun x p => by rw [convZero,e x p]) _ i l

#print axioms convPrim

end Witness
