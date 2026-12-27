import BridgeBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R]
variable {u : C R} {f g : Nat → C R}

def total (f : Nat → C R) : Nat → C R
  | 0 => real 0
  | n+1 => total f n + f n

def pow (z : C R) : Nat → C R
  | 0 => real 1
  | n+1 => pow z n * z

def product (f : Nat → C R) : Nat → C R
  | 0 => real 1
  | n+1 => product f n * f n

theorem magPow (z : C R) (n : Nat) : mag (pow z n) = (mag z)^n := by
  induction n with
  | zero => rw [pow,magReal zero_le_one,Semiring.pow_zero]
  | succ n ih => rw [pow,magMul,ih,Semiring.pow_succ]

theorem magProduct (f : Nat → C R) (n : Nat) :
    mag (product f n) = Count.prod (fun i => mag (f i)) n := by
  induction n with
  | zero => rw [product,magReal zero_le_one,Count.prod]
  | succ n ih => rw [product,magMul,ih,Count.prod]

theorem magTotal (f : Nat → C R) (n : Nat) :
    mag (total f n) ≤ Moments.partialSum (fun i => mag (f i)) n := by
  induction n with
  | zero => rw [total,magReal (le_refl _),Moments.partialSum]; exact le_refl _
  | succ n ih => rw [total,Moments.partialSum]; have := magAdd (total f n) (f n); grind

/-- A subsequence of finite partial sums approaching u suffices. -/
def Limit (f : Nat → C R) (u : C R) := ∀ e, 0 < e → ∃ n, mag (u-total f n) < e

theorem Limit.bound (h : Limit f u) (p : 0 < a)
    (d : ∀ n, a*Moments.partialSum (fun i => mag (f i)) n ≤ b) :
    a*mag u ≤ b := by
  by_cases g : b < a*mag u
  · obtain ⟨n,k⟩ := h ((a*mag u-b)*a⁻¹)
      (mul_pos (show 0 < a*mag u-b by grind) (inv_pos_iff.mpr p))
    have q := (lt_mul_inv_iff_mul_lt _ _ p).mp k
    have e : u-total f n + total f n = u := by
      cases u with
      | mk x y =>
        change C.mk (x-(total f n).re+(total f n).re) (y-(total f n).im+(total f n).im) = _
        congr 1 <;> grind
    have l := magAdd (u-total f n) (total f n)
    rw [e] at l
    have t := magTotal f n
    have := mul_le_mul_of_nonneg_left
      (show mag u ≤ mag (u-total f n)+Moments.partialSum (fun i => mag (f i)) n by grind)
      (show 0 ≤ a by grind)
    have := d n
    grind
  grind

abbrev Table (R : Type) := Nat → R → R

structure PositiveExpansion (P : C R → C R) (f : Table R) : Prop where
  data : ∃ α : Nat → R, (∀ i, 0 ≤ α i) ∧
    (∀ t, 0 ≤ t → High.Sum (fun i => α i*t^i) (f 0 t)) ∧
    ∀ z, Limit (fun i => real (α i)*pow z i) (P z)

theorem PositiveExpansion.bound {P : C R → C R} {a : Table R}
    (h : PositiveExpansion P a) (z : C R) : mag (P z) ≤ a 0 (mag z) := by
  obtain ⟨α,p,d,t⟩ := h.data
  have e : (fun i => mag (real (α i)*pow z i)) = fun i => α i*(mag z)^i := by
    funext i
    rw [magMul,magPow,magReal (p i)]
  have g : (1:R)*mag (P z) ≤ a 0 (mag z) := by
    apply (t z).bound zero_lt_one
    intro n
    rw [e,Semiring.one_mul]
    exact (d _ (magNN z)).1 n
  grind

#print axioms PositiveExpansion.bound

end Bridge
