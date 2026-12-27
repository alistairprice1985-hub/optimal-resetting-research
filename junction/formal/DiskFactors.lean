import DiskJet
import CountWeights
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Count
variable {u : Nat → R}

def Num (r : R) (u : Nat → R) (n : Nat) : Plane R :=
  fun x y => prod (fun i => num r (u i) x y) n

def Den (Z r : R) (u : Nat → R) (n : Nat) : Plane R :=
  fun x y => prod (fun i => den Z r (u i) x y) n

theorem boundary (h : rad Z x y = r^2) :
    Num r u n x y = Den Z r u n x y := by
  have e : (fun i => num r (u i) x y) = fun i => den Z r (u i) x y := by
    funext i
    have p := defect Z r (u i) x y
    rw [show (Z-x)^2+y^2 = r^2 by unfold rad at h; grind] at p
    grind
  unfold Num Den; rw [e]

theorem denRegular (Z r z : R) : Regular Z r (den Z r z) := by
  have e : den Z r z = norm (fun x _ => r^2-Z*(Z-z)+(Z-z)*x) (fun _ y => (Z-z)*y) := by
    funext x y; unfold den norm; grind
  rw [e]
  exact Regular.affine _ _

theorem Den.reg (Z r : R) (u : Nat → R) (n : Nat) : Regular Z r (Den Z r u n) := by
  induction n with
  | zero => exact Regular.const 1
  | succ n ih => exact ih.mul (denRegular _ _ _)

theorem numPos (hr : 0 < r) (hy : y ≠ 0) (z x : R) : 0 < num r z x y := by
  have h := sq_nonneg (a:=x-z)
  have p : 0 < y^2 := by
    by_cases v : 0 < y
    · have := mul_pos v v; grind
    have := mul_pos (show 0 < -y by grind) (show 0 < -y by grind)
    grind
  exact mul_pos (by have := mul_pos hr hr; grind) (by grind)

theorem Num.pos (hr : 0 < r) (hy : y ≠ 0) (x : R) (u : Nat → R) (n : Nat) :
    0 < Num r u n x y := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih (numPos hr hy (u n) x)

theorem prodPair {g : Nat → R} {h : Nat → R}
    (w : ∀ i, i < n → u i = g i*h i) :
    prod u n = prod g n * prod h n := by
  induction n with
  | zero => simp only [prod]; grind
  | succ n ih =>
    rw [prod,prod,prod,w n (by omega),ih (fun i hi => w i (by omega))]
    grind

theorem atAnchor (d : Disk Z a w v r) (q : Band u n a Z) :
    Num r u n w v = prod (fun i => factor Z r (u i) w v) n * Den Z r u n w v := by
  apply prodPair
  intro i hi
  obtain ⟨l,g⟩ := q i hi
  have p := d.pos
  have e := d.size
  have k : 0 < Z := by grind
  have h := mul_pos (mul_pos k p) (mul_pos k (show 0 < u i by grind))
  have h1 := d.boundNum l g
  have h2 : 0 ≤ num r (u i) w v := by
    have := sq_nonneg (a:=w-u i)
    have := sq_nonneg (a:=v)
    exact mul_nonneg sq_nonneg (by grind)
  have inv := Field.inv_mul_cancel (a:=den Z r (u i) w v) (by grind)
  unfold factor; rw [Field.div_eq_mul_inv]; grind

theorem atCenter (hz : 0 < Z) :
    Num Z u n Z 0 = (prod (fun i => 1-u i/Z) n)^2 * Den Z Z u n Z 0 := by
  have e : (prod (fun i => 1-u i/Z) n)^2 = prod (fun i => (1-u i/Z)^2) n := by
    induction n with
    | zero => simp only [prod]; grind
    | succ n ih => rw [prod,prod,Moments.pow_mul_base,ih]
  rw [e]
  apply prodPair
  intro i _
  have eq : Z*(1-u i/Z) = Z-u i := by
    have := Field.inv_mul_cancel (a:=Z) (by grind)
    rw [Field.div_eq_mul_inv]; grind
  have z := congrArg (fun t => Z^2*t^2) eq
  dsimp only at z
  unfold num den
  grind

#print axioms atAnchor
#print axioms atCenter

end DiskProof
