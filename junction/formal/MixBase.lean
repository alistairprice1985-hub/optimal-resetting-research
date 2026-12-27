import HighArm
import CoexistTransition
import ShortUnique
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Mix
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a q u v w : Nat → R} {Q m x y z r : R}

/-- Nonnegative modes indexed by naturals. The total may be zero. -/
structure Data (a q : Nat → R) (Q m : R) : Prop where
  mass : ∀ i, 0 ≤ a i
  freq : ∀ i, 0 ≤ q i ∧ q i ≤ Q
  bound : ∀ n, Moments.partialSum a n ≤ m

def S (r q : R) := (1+r*q)⁻¹
def f (a q : Nat → R) (r : R) (i : Nat) := a i*S r (q i)
def g (a q : Nat → R) (r : R) (i : Nat) := f a q r i*(q i*S r (q i))
def j (a q : Nat → R) (r : R) (i : Nat) := g a q r i*(q i*S r (q i))

theorem recip (hr : 0 ≤ r) (hq : 0 ≤ x) :
    0 < S r x ∧ S r x ≤ 1 ∧ S r x*(1+r*x)=1 := by
  have nn := mul_nonneg hr hq
  have l : 0 < 1+r*x := by grind
  have pos := inv_pos_iff.mpr l
  have e := Field.inv_mul_cancel (a:=1+r*x) (by grind)
  have := mul_nonneg (le_of_lt pos) nn
  unfold S
  grind

theorem Data.nn (d : Data a q Q m) (hr : 0 ≤ r) (i : Nat) :
    0 ≤ f a q r i ∧ 0 ≤ g a q r i ∧ 0 ≤ j a q r i := by
  have t := le_of_lt (recip hr (d.freq i).1).1
  have p := mul_nonneg (d.mass i) t
  have h := mul_nonneg (d.freq i).1 t
  exact ⟨p,mul_nonneg p h,mul_nonneg (mul_nonneg p h) h⟩

theorem boundedSum (hc : CompleteUnit R) (d : Data a q Q m)
    (hx : 0 ≤ x) (p : ∀ i, 0 ≤ u i) (b : ∀ i, u i ≤ x*a i) :
    ∃ y, High.Sum u y := by
  have t := d.bound 0
  rw [Moments.partialSum] at t
  have pos : 0 < 1+x*m := by have := mul_nonneg hx t; grind
  obtain ⟨y,_,ub,lo⟩ := Coexist.sup hc pos (fun y => ∃ n, y=Moments.partialSum u n)
    ⟨0,rfl⟩ (by
      rintro _ ⟨n,rfl⟩
      have h := Count.sum_mono (n:=n) (y:=fun i => x*a i) (fun i _ => b i)
      rw [Count.sum_scale] at h
      have := mul_le_mul_of_nonneg_left (d.bound n) hx
      exact ⟨Count.sum_nn (fun i _ => p i),by grind⟩)
  refine ⟨y, fun n => ub _ ⟨n,rfl⟩, ?_⟩
  intro c l
  by_cases cc : c < y
  · obtain ⟨v,⟨n,rfl⟩,h⟩ := lo (y-c) (by grind)
    have := l n
    grind
  grind

structure Has (a q : Nat → R) (r : R) (X : Jet R) : Prop where
  val : High.Sum (f a q r) X.v
  neg : High.Sum (g a q r) (-X.d)
  sec : ∃ y, X.dd=2*y ∧ High.Sum (j a q r) y

theorem Data.has (hc : CompleteUnit R) (d : Data a q Q m) (hr : 0 ≤ r) :
    ∃ X, Has a q r X := by
  have l : 0 ≤ Q := le_trans (d.freq 0).1 (d.freq 0).2
  have ub (i : Nat) : f a q r i ≤ 1*a i := by
    have := mul_le_mul_of_nonneg_left (recip hr (d.freq i).1).2.1 (d.mass i)
    unfold f; grind
  have t (i : Nat) : 0 ≤ q i*S r (q i) ∧ q i*S r (q i) ≤ Q := by
    obtain ⟨p,h,_⟩ := recip hr (d.freq i).1
    have := mul_le_mul_of_nonneg_left h (d.freq i).1
    have := (d.freq i).2
    exact ⟨mul_nonneg (d.freq i).1 (le_of_lt p),by grind⟩
  have ub' (i : Nat) : g a q r i ≤ Q*a i := by
    have := product (d.nn hr i).1 (t i).1 (ub i) (t i).2
    unfold g; grind
  have ub'' (i : Nat) : j a q r i ≤ Q^2*a i := by
    have := product (d.nn hr i).2.1 (t i).1 (ub' i) (t i).2
    unfold j; grind
  obtain ⟨x,v⟩ := boundedSum hc d zero_le_one (fun i => (d.nn hr i).1) ub
  obtain ⟨y,b⟩ := boundedSum hc d l (fun i => (d.nn hr i).2.1) ub'
  obtain ⟨z,c⟩ := boundedSum hc d sq_nonneg (fun i => (d.nn hr i).2.2) ub''
  refine ⟨⟨x,-y,2*z⟩, v, ?_, z,rfl,c⟩
  change High.Sum _ (- -y)
  rw [show - -y=y by grind]; exact b

theorem tailIneq (p : ∀ a b : R, 0 ≤ b^2*x-2*a*b*y+a^2*z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : y^2 ≤ x*z := by
  by_cases l : 0 < x
  · have := p x y
    apply YLow.cancel l
    grind
  by_cases h : 0 < y
  · have e : 0 < y^2 := by have := mul_pos h h; grind
    have := mul_pos e (show 0 < 2+z by grind)
    have := p y (1+z)
    rw [show x=0 by grind] at this
    grind
  rw [show y=0 by grind, show x=0 by grind]
  grind

theorem Has.tail {X : Jet R} (d : Data a q Q m) (hr : 0 ≤ r) (h : Has a q r X) :
    Tail X := by
  obtain ⟨z,eq,s⟩ := h.sec
  have l := h.val.1 0
  have b := h.neg.1 0
  have c := s.1 0
  rw [Moments.partialSum] at l b c
  have t : (-X.d)^2 ≤ X.v*z := by
    apply tailIneq _ l b c
    intro A B
    have k := High.transferSum (a:=B^2) (b:=-2*A*B) (c:=A^2)
      (fun i => (d.nn hr i).1) (fun i => (d.nn hr i).2.1) (fun i => (d.nn hr i).2.2)
      h.val h.neg s (by
        intro i
        have := mul_nonneg (d.nn hr i).1 (sq_nonneg (a:=B-A*(q i*S r (q i))))
        unfold j g
        grind)
    grind
  exact ⟨l,b,by grind,by rw [eq]; grind⟩

#print axioms Has.tail
#print axioms Data.has
end Short.Mix
