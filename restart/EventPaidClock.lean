import EventPaidRace
import EventPaidLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace EventPaid
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {S V : R → R} {t : R}

theorem Survival.compare (s : Survival S) (v : Survival V)
    (hc : CompleteUnit R) (ht : 0 ≤ t) : S t ≤ V t := by
  apply Classical.byContradiction
  intro bad
  have pp : 0 < t+1 := by grind
  obtain ⟨η,hη,h,_⟩ := smaller
    (mul_pos (show 0 < S t-V t by grind) (inv_pos_iff.mpr pp)) zero_lt_one
  have tiny := (lt_mul_inv_iff_mul_lt _ _ pp).mp h
  have b : S t-V t ≤ η*t := by
    apply extend hc hη (fun x => S x-V x ≤ η*x) _ _ t ht
    · rw [s.start,v.start]; grind
    · intro x d hx hd small ih
      obtain ⟨p,u,_,b⟩ := s.bounds d hd
      have q := (v.bounds d hd).2.2.1
      have dd := mul_le_mul_of_nonneg_left (s.bounds d hd).2.2.1 hd
      have := mul_le_mul_of_nonneg_right small hd
      have e : S d-V d ≤ η*d := by grind
      obtain ⟨vn,vu,_⟩ := v.bounds x hx
      have a := mul_le_mul_of_nonneg_right ih p
      have b := mul_le_mul_of_nonneg_left u (mul_nonneg (show 0 ≤ η by grind) hx)
      have c := mul_le_mul_of_nonneg_left e vn
      have d' := mul_le_mul_of_nonneg_right vu (mul_nonneg (show 0 ≤ η by grind) hd)
      rw [s.add _ _ hx hd,v.add _ _ hx hd]
      grind
  grind

theorem Survival.unique (s : Survival S) (v : Survival V)
    (hc : CompleteUnit R) (ht : 0 ≤ t) : S t = V t := by
  have := s.compare v hc ht
  have := v.compare s hc ht
  grind

/-- For a clock at rate a winning against another at rate b, the
cumulative winning mass and its full mass are determined by bounds
from independent rectangular events. -/
def Winner (S : R → R) (a b w : R) :=
  Bracket (cdf S a) (fun t => S (b*t)) (fun t => w*cdf S (a+b) t) ∧
  (∀ F, Bracket (cdf S a) (fun t => S (b*t)) F →
     ∀ t, 0 ≤ t → F t = w*cdf S (a+b) t) ∧
  AtInfinity (fun t => w*cdf S (a+b) t) w

theorem Survival.win (s : Survival S) (hc : CompleteUnit R)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) :
    Winner S a b (a*(a+b)⁻¹) :=
  ⟨s.winner ha hb hp,fun _ F _ ht => s.winnerUnique hc ha hb hp F ht,
    s.tail hp (mul_nonneg ha (by have := inv_pos_iff.mpr hp; grind))⟩

variable {A : Matrix R} {p : Nat → R} {xs : List Nat} {r : R} {i : Nat}

/-- The active holding mean, independent winner labels and the
partition of the first-event CDF, including the case of no resetting. -/
theorem stateClock (hc : CompleteUnit R) (s : Survival S) (work : Works xs A)
    (hr : 0 ≤ r) (hi : i ∈ xs) :
    let a := A i i
    let m := holding A r i
    (∀ t, 0 ≤ t → S ((a+r)*t) = S (a*t)*S (r*t)) ∧
    Winner S a r (a*m) ∧ Winner S r a (r*m) ∧
    a*m + r*m = 1 ∧
    (∀ t, a*m*cdf S (a+r) t + r*m*cdf S (r+a) t = cdf S (a+r) t) ∧
    Bracket (fun t => t) (fun t => S ((a+r)*t)) (fun t => m*cdf S (a+r) t) ∧
    (∀ F, Bracket (fun t => t) (fun t => S ((a+r)*t)) F →
      ∀ t, 0 ≤ t → F t = m*cdf S (a+r) t) ∧
    AtInfinity (fun t => m*cdf S (a+r) t) m := by
  have a := Transient.diagonal work i hi
  have nn : 0 ≤ A i i := by grind
  have hp : 0 < A i i+r := by grind
  have swap : r+A i i=A i i+r := by grind
  have e := s.win hc hr nn (by grind)
  rw [swap] at e
  have sum : A i i*holding A r i + r*holding A r i = 1 := by
    have := Field.inv_mul_cancel (show A i i+r ≠ 0 by grind)
    unfold holding; grind
  refine ⟨fun _ ht => s.race nn hr ht,s.win hc nn hr hp,e,sum,?_,s.area hp,
    fun _ F _ ht => s.areaUnique hc hp F ht,
    s.tail hp (by have := holdingPos work hr i hi; grind)⟩
  intro t
  rw [swap,←Semiring.right_distrib,sum]
  grind

/-- Conditional on the ordinary clock winning, destinations use the
no-reset kernel and its missing mass is absorption. The other clock
selects a fresh destination with law p. -/
theorem splitKernel (work : Works xs A) (hr : 0 ≤ r) (hi : i ∈ xs) (p : Nat → R)
    (j : Nat) :
    kernel A p r i j = (A i i*holding A r i)*kernel A p 0 i j +
      (r*holding A r i)*p j := by
  rw [probabilities work hr p i hi,probabilities work (r:=0) (by grind) p i hi]
  have := Field.inv_mul_cancel (show A i i ≠ 0 by have := Transient.diagonal work i hi; grind)
  unfold holding
  rw [show A i i+0=A i i by grind]
  grind

/-- Distribution-level derivation of the charged event recursion. -/
theorem splitReward (work : Works xs A) (hi : i ∈ xs) (p : Nat → R)
    (r b : R) (D : Charge R) (n : Nat) :
    let x := reward xs A p r b D n
    let m := holding A r i
    reward xs A p r b D (n+1) i =
      b*m + total xs (fun j =>
        (A i i*m)*kernel A p 0 i j*x j + (r*m)*p j*fresh D (x j)) := by
  dsimp only
  rw [reward]
  apply congrArg (fun v => b*holding A r i + v)
  apply congrTotal
  intro j _
  rw [probabilities work (r:=0) (by grind) p i hi]
  have := Field.inv_mul_cancel (show A i i ≠ 0 by have := Transient.diagonal work i hi; grind)
  unfold holding
  rw [show A i i+0=A i i by grind]
  grind

#print axioms Survival.unique
#print axioms stateClock
#print axioms splitKernel
#print axioms splitReward
end EventPaid
