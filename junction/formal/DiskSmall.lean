import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u : Nat → R} {F : Plane R}

theorem discount (ht : 0 < t) (h : rad 0 w v ≤ 2*t^2) (z0 : 0 ≤ z) (zt : z ≤ t) :
    0 ≤ Count.num (8*t) z w v ∧ 2*Count.num (8*t) z w v ≤ Count.den 0 (8*t) z w v := by
  have b := Count.product z0 z0 zt zt
  have c := sq_nonneg (a:=w-z)
  have d := sq_nonneg (a:=w+z)
  have k := sq_nonneg (a:=v)
  have p := mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ t by grind)
  unfold rad at h
  have s : (w-z)^2+v^2 ≤ 6*t^2 := by grind
  have l : 32*t^2 ≤ (8*t)^2-(0-w)*(0-z) := by grind
  have m := Count.product (show 0 ≤ 32*t^2 by grind) (show 0 ≤ 32*t^2 by grind) l l
  have n := mul_le_mul_of_nonneg_left s (sq_nonneg (a:=8*t))
  have a := mul_nonneg k (sq_nonneg (a:=0-z))
  have e := sq_nonneg (a:=t^2)
  unfold Count.num Count.den
  exact ⟨mul_nonneg sq_nonneg (by grind),by grind⟩

theorem discount_all (ht : 0 < t) (h : rad 0 w v ≤ 2*t^2) (band : Count.Band u n 0 t) :
    0 ≤ Num (8*t) u n w v ∧ 2^n*Num (8*t) u n w v ≤ Den 0 (8*t) u n w v := by
  induction n with
  | zero =>
    simp only [Num,Den,Count.prod,Semiring.pow_zero]
    grind
  | succ n ih =>
    obtain ⟨np,q⟩ := ih (fun i hi => band i (by omega))
    obtain ⟨a,b⟩ := band n (by omega)
    obtain ⟨l,m⟩ := discount ht h a b
    have g := Count.product
      (mul_nonneg (High.pow_nn (show (0:R) ≤ 2 by grind) n) np)
      (show 0 ≤ 2*Count.num (8*t) (u n) w v by grind) q m
    refine ⟨mul_nonneg np l,?_⟩
    change 2^(n+1)*(Num (8*t) u n w v*Count.num (8*t) (u n) w v) ≤
      Den 0 (8*t) u n w v * Count.den 0 (8*t) (u n) w v
    rw [Semiring.pow_succ]; grind

theorem smallDisk (hc : CompleteUnit R) (ht : 0 < t) (h : rad 0 w v ≤ 2*t^2)
    (band : Count.Band u n 0 t)
    (s : Interior F 0 (8*t) u n)
    (cont : ∀ x y, rad 0 x y = (8*t)^2 → Near x y (Cont F))
    (fp : 0 < F w v) (edge : ∀ x y, rad 0 x y = (8*t)^2 → F x y ≤ 2^p*F w v) :
    n ≤ p := by
  have positive := mul_pos ht ht
  have q : ∀ i, i < n → rad 0 (u i) 0 < (8*t)^2 := by
    intro i j
    obtain ⟨l,k⟩ := band _ j
    have := Count.product l l k k
    unfold rad; grind
  obtain ⟨G,reg,e⟩ := s.deflate (by grind) q cont
  have inside : rad 0 w v ≤ (8*t)^2 := by grind
  have l : Den 0 (8*t) u n w v*G w v ≤ 2^p*F w v := by
    apply maxPrinciple hc (by grind) ((Den.reg _ _ _ _).mul reg)
      (mul_nonneg (High.pow_nn (by grind) _) (by grind)) _ inside
    intro x y a
    have z := edge x y a
    rw [e x y (by grind),boundary a] at z
    exact z
  obtain ⟨pn,k⟩ := discount_all ht h band
  have f := e w v inside
  have gp : 0 ≤ G w v := by
    by_cases p : G w v < 0
    · have := mul_nonpos_of_nonneg_of_nonpos pn (show G w v ≤ 0 by grind)
      grind
    grind
  apply Moments.pow_reflect (show (1:R) < 2 by grind)
  apply (mul_le_mul_iff_of_pos_right fp).mp
  have := mul_le_mul_of_nonneg_right k gp
  rw [f] at l ⊢
  grind

#print axioms smallDisk

end DiskProof
