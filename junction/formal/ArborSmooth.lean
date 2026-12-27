import ArborEstimate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {W : Tree R}

theorem enlarge (p : 0<B) (q : 0<A) (z : 0≤a) (hs : 0<s) :
    ∃ D, 0<D ∧ ∀ t, s≤2*(s+t) → B+(a+1)*A≤(s+t)*D := by
  let Z := B+(a+1)*A
  have v : 0<Z := by have := mul_pos (show 0<a+1 by grind) q; unfold Z; grind
  let D := 2*Z*s⁻¹
  have d : 0<D := mul_pos (by grind) (inv_pos_iff.mpr hs)
  have e : D*s=2*Z := by
    unfold D
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  refine ⟨D,d,?_⟩
  intro t i
  have := mul_le_mul_of_nonneg_right i (le_of_lt d)
  change Z≤_
  grind

theorem Family.taylor (a : Family c b d e W) (hc : CompleteUnit R)
    (hs : 0<s) (n : Nat) :
    ∃ B, 0<B ∧ ∀ t, s≤2*(s+t) →
      Boxed c b d e (B*t^2) (remT t (n:R) (a.P (s+t) n) (a.P s n) (a.P s (n+1))) := by
  have p := a.series _ hs
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro t k
    have u := a.series (s+t) (by grind)
    rw [p.seed,u.seed,Semiring.natCast_zero]
    have z := sq_nonneg (a:=t)
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro x hx <;>
      dsimp only [cap,dist,remT,remainder,unit] <;> grind
  | succ i ih =>
    obtain ⟨B,b0,j⟩ := ih
    obtain ⟨D,d0,h⟩ := enlarge b0 (Moments.power_pos (inv_pos_iff.mpr hs) (i+2))
      (Moments.cast_nn i) hs
    refine ⟨D,d0,?_⟩
    intro t k
    have m : 0<s+t := by grind
    have u := a.series _ m
    have eq := (u.eqn i).remainder (p.eqn i) (p.eqn (i+1)) hc (i:R)
    have q := (j t k).add ⟨p.nn hc hs (i+2),p.bound hc hs (i+2)⟩
      (by have := Moments.cast_nn (R:=R) i; grind) (h t k)
    rw [Semiring.natCast_succ]
    refine ⟨eq.pos hc m q.1,eq.major hc m (mul_nonneg (le_of_lt d0) (sq_nonneg (a:=t))) ?_⟩
    rw [←Semiring.mul_assoc]
    exact q.2

#print axioms Family.taylor

end Arbor
