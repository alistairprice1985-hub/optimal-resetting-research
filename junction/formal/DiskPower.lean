import DiskJensen
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

/-- Integer steps of size t attain a desired threshold. -/
theorem stepCount (hc : CompleteUnit R) (tpos : 0 < t) (bpos : 0 < B) :
    ∃ n : Nat, B < (n:R)*t ∧ (n:R)*t ≤ B+t := by
  have big : ∃ n : Nat, B < (n:R)*t := by
    apply Classical.byContradiction
    intro h
    let S := fun u => ∃ n : Nat, u = (n:R)*t
    have small : ∀ u, S u → 0 ≤ u ∧ u ≤ B := by
      rintro u ⟨n,rfl⟩
      have b : ¬B < (n:R)*t := fun l => h ⟨n,l⟩
      exact ⟨mul_nonneg (Moments.cast_nn n) (by grind),by grind⟩
    obtain ⟨r,q,l⟩ := High.boundedLub hc S ⟨0,by rw [Semiring.natCast_zero]; grind⟩ bpos small
    have := l (r-t) (by
      rintro u ⟨n,rfl⟩
      have v := q _ ⟨n+1,rfl⟩
      rw [Semiring.natCast_succ] at v
      grind)
    grind
  obtain ⟨n,h⟩ := big
  induction n with
  | zero => rw [Semiring.natCast_zero] at h; grind
  | succ n ih =>
    by_cases e : B < (n:R)*t
    · exact ih e
    exact ⟨n+1,h,by rw [Semiring.natCast_succ]; grind⟩

theorem constSum (a : R) (n : Nat) :
    Moments.partialSum (fun _ => a) n = (n:R)*a := by
  induction n with
  | zero => rw [Moments.partialSum,Semiring.natCast_zero]; grind
  | succ n ih => rw [Moments.partialSum,ih,Semiring.natCast_succ]; grind

theorem prodConst (a : R) (n : Nat) : Count.prod (fun _ => a) n = a^n := by
  induction n with
  | zero => rw [Count.prod,Semiring.pow_zero]
  | succ n ih => rw [Count.prod,ih,Semiring.pow_succ]

theorem powerCost (h : 0 ≤ a) (l : a ≤ 1) (v : 1 ≤ a^n*2^p) :
    (n:R)*(1-a) ≤ 2*(p:R)+1 := by
  rw [←prodConst] at v
  have := Count.cost (fun _ _ => ⟨h,l⟩) v
  unfold Count.losses at this
  rw [constSum] at this
  exact this

theorem extract (pos : 0 < a) (h : a ≤ 1) (eq : a*b = 1)
    (e : b^n ≤ 2^p) : (n:R)*(1-a) ≤ 2*(p:R)+1 := by
  apply powerCost (by grind) h
  have q := mul_le_mul_of_nonneg_left e (High.pow_nn (show 0 ≤ a by grind) n)
  rw [←Moments.pow_mul_base,eq,Semiring.one_pow] at q
  exact q

theorem crossing (hc : CompleteUnit R) (p : Nat) (ht : 0 < t) (h : 4*t ≤ Z) :
    ∃ n : Nat, (2*(p:R)+1)*Z < (n:R)*t ∧ (n:R)*t ≤ (2*(p:R)+2)*Z := by
  have hp := Moments.cast_nn (R:=R) p
  obtain ⟨n,j,k⟩ := stepCount hc ht (mul_pos (show 0 < 2*(p:R)+1 by grind)
    (show 0 < Z by grind))
  exact ⟨n,j,by grind⟩

#print axioms crossing

end DiskProof
