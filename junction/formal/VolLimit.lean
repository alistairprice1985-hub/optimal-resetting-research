import VolBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L x r m t : R} {f g : R → R} {op : Op L} {U V : R → R → R}

theorem squeeze (hc : CompleteUnit R) (h : ∀ n : Nat, 2^n*r ≤ m) : r ≤ 0 := by
  by_cases a : 0 < r
  · have q := h 0
    rw [Semiring.pow_zero] at q
    obtain ⟨n,p,_⟩ := DiskProof.stepCount hc a (show 0 < m by grind)
    have gg (i : Nat) : (i:R)+1 ≤ (2:R)^i := by
      induction i with
      | zero => rw [Semiring.natCast_zero,Semiring.pow_zero]; grind
      | succ i ih =>
        have v := Moments.cast_nn (R:=R) i
        rw [Semiring.natCast_succ,Semiring.pow_succ]
        grind
    have t := mul_le_mul_of_nonneg_right (gg n) (le_of_lt a)
    have := h n
    grind
  grind

theorem residual (s : Solves op f U) (hr : 0 ≤ r) (hx : Inside L x) (n : Nat) :
    r^n*iter op (U r) n x ≤ U r x := by
  have sn := Count.sum_nn (n:=n) (x:=term (coeff op f x) r)
    (fun i _ => (s.entire hx).pos hr i)
  have := s.exact hr hx n
  grind

theorem Solves.represent (hc : CompleteUnit R) (s : Solves op f U)
    (v : Solves op (mono 0) V) (hx : Inside L x) :
    Represents (coeff op f x) (fun r => U r x) := by
  intro r hr
  refine ⟨s.upper hr hx,?_⟩
  intro c ub
  obtain ⟨m,pm,b⟩ := s.ub r hr
  have t : 0 ≤ 2*r := by grind
  have j : Below L (U r) (scale m (V (2*r))) := by
    intro y hy
    have m1 := v.equation (2*r) t y hy
    unfold mono at m1
    rw [Semiring.pow_zero] at m1
    have h := mul_nonneg t (op.nn (v.test _ t) (v.sign _ t) _ hy)
    have l := mul_le_mul_of_nonneg_left (show 1 ≤ V (2*r) y by grind) pm
    have := b y hy
    unfold scale
    grind
  have k (n : Nat) : 2^n*(U r x-c) ≤ m*V (2*r) x := by
    have lower : U r x-c ≤ r^n*iter op (U r) n x := by
      have e := s.exact hr hx n
      have := ub n
      grind
    have a := mul_le_mul_of_nonneg_left lower (High.pow_nn (show (0:R) ≤ 2 by grind) n)
    have e := estimate (s.test _ hr) (v.test _ t) j n _ hx
    unfold scale at e
    have u := mul_le_mul_of_nonneg_left e (High.pow_nn t n)
    have w := mul_le_mul_of_nonneg_left (residual v t hx n) pm
    rw [Moments.pow_mul_base] at u w
    grind
  have := squeeze hc k
  grind

theorem endpoint (l : 0 ≤ L) : Inside L L := ⟨l,le_refl _⟩

theorem identify (hc : CompleteUnit R) (s : Solves op f U)
    (v : Solves op (mono 0) V) (hx : Inside L x) {A : R → Jet R}
    (p : Realizes (coeff op f x) A) (hr : 0 ≤ r) : (A r).v=U r x := by
  have q := s.represent hc v hx r hr
  exact le_antisymm ((p.val r hr).2 _ q.1) (q.2 _ (p.val r hr).1)

#print axioms Solves.represent
#print axioms identify
end Short.Vol
