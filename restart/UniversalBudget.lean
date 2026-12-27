import UniversalCore
open Std Lean.Grind Lean.Grind.OrderedRing Mixture
namespace Universal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {d : Nat} {B C : R} {p q : R → R}

theorem bigPow (n : Nat) : (16:R) ≤ 16^(n+1) := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ (16:R) (n+1)]; grind

theorem budget (n : Nat) :
    (5*(4:R)^n+2)*((2^(n+2)-1)*3) < 2*16^(max (n+1) 2) := by
  cases n with
  | zero => rw [show max (0+1) 2 = 2 by decide]; grind
  | succ n =>
    rw [show max (n+1+1) 2 = n+2 by omega]
    induction n with
    | zero => grind
    | succ n ih =>
      have b := twoPow (R:=R) (n+1+2)
      have c := fourPow (R:=R) (n+1)
      have t := mul_nonneg (show (0:R) ≤ 4^(n+1) by grind)
        (show (0:R) ≤ 2^(n+1+2)-2 by
          have := twoPow (R:=R) (n+2)
          rw [Semiring.pow_succ (2:R) (n+2)]
          grind)
      have y := bigPow (R:=R) (n+1)
      rw [Semiring.pow_succ (4:R) (n+1),Semiring.pow_succ (2:R) (n+1+2),
        Semiring.pow_succ (16:R) (n+2)]
      grind

theorem parameters (n : Nat) :
    0 < eps (R:=R) (n+1) ∧ 0 < rate (R:=R) (n+1) ∧
    4 ≤ 5*(2-rate (R:=R) (n+1)) ∧
    (5*(4:R)^n+2)*(eps (n+1)*((2^(n+2)-1)*3)) < 2 := by
  have big : (16:R) ≤ 16^(max (n+1) 2) := by
    rw [show max (n+1) 2 = max n 1 + 1 by omega]
    exact bigPow _
  have ep : 0 < eps (R:=R) (n+1) := invPos (by grind)
  have ev : eps (R:=R) (n+1)*16^(max (n+1) 2)=1 :=
    Field.inv_mul_cancel (show (16:R)^(max (n+1) 2) ≠ 0 by grind)
  have k := mul_le_mul_of_nonneg_left big (show 0 ≤ eps (R:=R) (n+1) by grind)
  have h := mul_lt_mul_of_pos_left (budget (R:=R) n) ep
  refine ⟨ep,?_,?_,?_⟩
  · unfold rate; rcases sign (R:=R) (n+1+1) with g|g <;> rw [g] <;> grind
  · unfold rate; rcases sign (R:=R) (n+1+1) with g|g <;> rw [g] <;> grind
  · grind

theorem firstStep {n : Nat} {a e : R} (hb : 0 ≤ B) (he : 0 < e)
    (ha : 0 < a) (hr : 4 ≤ 5*(2-a))
    (h : Bound (n+1) B p) (b : (5*4^n+2)*(e*B) < 2) :
    Mixture.Serial a (n+1) (fun z => 1+e*p z) := by
  obtain ⟨x,q,l,u,hq,f⟩ := h
  have j := mul_le_mul_of_nonneg_left l (show 0 ≤ e by grind)
  have eb := mul_nonneg (show 0 ≤ e by grind) hb
  have v := mul_le_mul_of_nonneg_left (fourPow (R:=R) n) eb
  let w := (2:R)⁻¹*(1+e*x)
  have wp : 0 < w := mul_pos (invPos (by grind)) (by grind)
  have w2 : 2*w = 1+e*x := by
    have k := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
    unfold w; grind
  have step := mul_le_mul_of_nonneg_left hr (show 0 ≤ w by grind)
  have next : 4^n*(e*B) < (2-a)*w := by grind
  have rest := realize hb (by grind) ha (by grind) hq next
  refine ⟨w,_,wp,rest,?_⟩
  intro z; dsimp; rw [f]; grind

#print axioms parameters
#print axioms firstStep
end Universal
