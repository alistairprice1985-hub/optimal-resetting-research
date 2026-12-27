import Prescribed
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Mixture Universal
namespace PaidKnots
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n : Nat} {B C a c : R} {q : R → R}

def denom (n : Nat) (a r : R) := (r+a)*(2+r)^n

theorem monomial (n : Nat) : Norm n (1:R) (fun r => r^n) := by
  induction n with
  | zero => exact ⟨1,by grind,by grind,fun r => Semiring.pow_zero r⟩
  | succ n ih =>
    have e : (fun r : R => r^(n+1))=(fun r => r*r^n) := by
      funext r; rw [Semiring.pow_succ]; grind
    rw [e]; exact ih.shift

/-- Uniform coefficient budget after removing the monic top term.
The extra state has a rate in (0,2]. -/
theorem denomBound (n : Nat) :
    ∃ C : R, 0 ≤ C ∧ ∀ a : R, 0 < a → a ≤ 2 →
      Norm n C (fun r => denom n a r - r^(n+1)) := by
  induction n with
  | zero =>
    refine ⟨2,by grind,?_⟩
    intro a ha hu
    exact ⟨a,by grind,by grind,fun r => by unfold denom; grind⟩
  | succ n ih =>
    obtain ⟨C,hC,k⟩ := ih
    refine ⟨2*C+C+2*1,by grind,?_⟩
    intro a ha hu
    have p := k a ha hu
    have q := p.pad.scale (X:=2) (x:=2) (by grind) (by grind)
    have s := (monomial (R:=R) (n+1)).scale (X:=2) (x:=2) (by grind) (by grind)
    have e : (fun r : R => denom (n+1) a r-r^(n+1+1)) =
        (fun r => 2*(denom n a r-r^(n+1))+r*(denom n a r-r^(n+1))+2*r^(n+1)) := by
      funext r; unfold denom; rw [Semiring.pow_succ (2+r) n,Semiring.pow_succ r (n+1)]
      grind
    rw [e]
    exact (q.add p.shift).add s

open Prescription

/-- The leading coefficient and remainder of a nonempty normalized
knot product. The price of unbounded nonnegative knots is a leading
coefficient that can be arbitrarily small. -/
theorem knotLead (xs : List R) (l : xs.length=n+1) (nn : ∀ x ∈ xs, 0 ≤ x) :
    ∃ c : R, 0 < c ∧ c ≤ 1 ∧
      Norm n 1 (fun r => factors xs r - c*r^(n+1)) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at l
    | cons a xs =>
      have h := nn a (by simp)
      have e : xs=[] := by simpa using l
      subst xs
      have ip := inv_pos_iff.mpr (show 0 < 1+a by grind)
      have iv := Field.inv_mul_cancel (show 1+a ≠ 0 by grind)
      have := mul_nonneg h (show 0 ≤ (1+a)⁻¹ by grind)
      refine ⟨(1+a)⁻¹,ip,by grind,-(a*(1+a)⁻¹),by grind,by grind,?_⟩
      intro r; simp only [factors]; grind
  | succ n ih =>
    cases xs with
    | nil => simp at l
    | cons a xs =>
      have h := nn a (by simp)
      have e : xs.length=n+1 := by simpa using l
      have m : ∀ x ∈ xs, 0 ≤ x := fun x hx => nn x (by simp [hx])
      obtain ⟨c,cp,cu,b⟩ := ih xs e m
      have k := knotNorm m
      rw [e] at k
      have ip := inv_pos_iff.mpr (show 0 < 1+a by grind)
      have iv := Field.inv_mul_cancel (show 1+a ≠ 0 by grind)
      have pn := mul_nonneg h (show 0 ≤ (1+a)⁻¹ by grind)
      have := mul_le_mul_of_nonneg_right cu (show 0 ≤ (1+a)⁻¹ by grind)
      refine ⟨c*(1+a)⁻¹,mul_pos cp ip,by grind,?_⟩
      have g := b.shift.scale (x:=(1+a)⁻¹) (X:=(1+a)⁻¹) (by grind) (by grind)
      have h' := k.scale (x:= -(a*(1+a)⁻¹)) (X:=a*(1+a)⁻¹) (by grind) (by grind)
      have eq : (fun r => factors (a::xs) r-c*(1+a)⁻¹*r^(n+1+1)) =
          fun r => (1+a)⁻¹*(r*(factors xs r-c*r^(n+1))) + -(a*(1+a)⁻¹)*factors xs r := by
        funext r
        rw [factors,Semiring.pow_succ r (n+1)]
        grind
      rw [eq]
      exact (g.add h').grow (by grind)

/-- Subtracting the delayed leading term drops one degree. -/
theorem reduce (lead : Norm n B (fun r => q r-c*r^(n+1)))
    (hp : 0 < c) (hu : c ≤ 1)
    (hd : Norm n C (fun r => denom n a r - r^(n+1))) :
    Norm n (B+C) (fun r => q r-c*denom n a r) := by
  have v := hd.scale (X:=1) (x:= -c) (by grind) (by grind)
  have eq : (fun r => q r-c*denom n a r) =
      fun r => (q r-c*r^(n+1)) + -c*(denom n a r-r^(n+1)) := by
    funext r; grind
  rw [eq]
  exact (lead.add v).grow (by grind)

def budget (n : Nat) (B : R) := (4:R)^n*((2^(n+1)-1)*B)

theorem budgetPos (n : Nat) (h : 0 < B) : 0 < budget n B := by
  have h1 := fourPow (R:=R) n
  have h2 := twoPow (R:=R) n
  exact mul_pos (by grind) (mul_pos (by rw [Semiring.pow_succ]; grind) h)

def price (e c : R) := e*(1+c*e)⁻¹
def stage (n : Nat) (e : R) := 1-(-1:R)^(n+1)*e

theorem setup (n : Nat) (hb : 0 < B) :
    ∃ e : R, 0 < e ∧ 0 < stage n e ∧ stage n e ≤ 2 ∧ 2 ≤ 3*(2-stage n e) ∧
      ∀ c : R, 0 < c → c ≤ 1 →
      0 < price e c ∧ 0 < price e c*c ∧ price e c*c < 1 ∧ price e c*budget n B < 1 := by
  have b := budgetPos n hb
  obtain ⟨e,he,a,d⟩ := smaller (inv_pos_iff.mpr (show (0:R)<4 by grind)) (inv_pos_iff.mpr b)
  have i := Field.inv_mul_cancel (show (4:R) ≠ 0 by grind)
  have tiny := mul_lt_mul_of_pos_right a (show (0:R)<4 by grind)
  have ib := Field.inv_mul_cancel (show budget n B ≠ 0 by grind)
  have small := mul_lt_mul_of_pos_right d b
  have range : 0 < stage n e ∧ stage n e ≤ 2 ∧ 2 ≤ 3*(2-stage n e) := by
    unfold stage
    rcases sign (R:=R) (n+1) with h|h <;> rw [h] <;> grind
  refine ⟨e,he,range.1,range.2.1,range.2.2,?_⟩
  intro c cp cu
  have ce := mul_pos cp he
  have pp : 0 < price e c := mul_pos he (invPos (by grind))
  have eq : price e c*(1+c*e)=e := by
    unfold price; rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have := mul_pos pp ce
  have u : price e c ≤ e := by grind
  have := mul_le_mul_of_nonneg_left cu (show 0 ≤ price e c by grind)
  have := mul_le_mul_of_nonneg_right u (show 0 ≤ budget n B by grind)
  exact ⟨pp,mul_pos pp cp,by grind,by grind⟩

theorem atMinus {e : R} (he : 0 < e) (hp : 0 < c) (norm : q (-1)=(-1:R)^(n+1)) :
    stage n e = 1 - (q (-1)-c*denom n (stage n e) (-1))*price e c := by
  have ce := mul_pos hp he
  have eq : price e c*(1+c*e)=e := by
    unfold price; rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have q1 : ((2:R)+ -1)^n=1 := by
    clear norm
    rw [show (2:R)+ -1=1 by grind]
    induction n with
    | zero => rw [Semiring.pow_zero]
    | succ n ih => rw [Semiring.pow_succ,ih,Semiring.mul_one]
  unfold denom
  rw [q1,norm]
  have id := congrArg (fun x => (-1:R)^(n+1)*x) eq
  unfold stage
  grind

#print axioms knotLead
#print axioms setup
#print axioms atMinus
end PaidKnots
