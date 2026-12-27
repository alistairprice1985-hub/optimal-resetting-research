import WitnessRemainder
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {u v' : C R} {T : R}

structure Residue (B E T : R) (u : C R) (cost : R) : Prop where
  data : ∃ (d m r : C R) (x w : R), mag d ≤ B ∧ Size B 2 T m ∧
    Remainder B E T x r ∧ 0≤w ∧ cost=w*(2*x^2+T) ∧
    u=real w*(d*m+real 2*(d*d*d)*(r*r))

theorem Residue.bound (u : C R) (h : Residue B E T u c) (p : 32≤B) (q : 0≤T) :
    Size B 10 c u := by
  obtain ⟨d,m,r,x,w,l,g,v,y,z,a⟩ := h.data
  have e := Size.mk l
  have b : 2≤B := by grind
  have j := sq_nonneg (a:=x)
  have s := v.bound p q
  have t := ((Size.two b).times ((e.times e).times e)).wproduct s
  have l1 : Size B 9 (2*x^2+T) (d*m) :=
    (e.wproduct g).weaken (by grind) (by omega) (by grind) q
  have k := l1.weightSum t b (by grind)
  rw [z,a]
  exact (Size.realWeight y).mul k

structure SquareSum (B : R) (u : C R) : Prop where
  data : ∃ (a b c m z : C R) (x y E T : R) (f : Nat → C R) (w : Nat → R),
    u=a*b+c*m+z ∧ Size B 1 x a ∧ Size B 1 y b ∧ 0≤x ∧ 0≤y ∧ x*y≤1 ∧
    Size B 2 1 (c*m) ∧ 0≤T ∧ Limit f z ∧
    (∀ i, Residue B E T (f i) (w i)) ∧ ∀ n, Moments.partialSum w n≤1

theorem SquareSum.bound (p : 32≤B) (h : SquareSum B u) : Size B 11 1 u := by
  obtain ⟨a,b,c,m,z,x,y,E,T,f,w,e,l,r,q,t,v,s,g,d,j,k⟩ := h.data
  have l1 : Size B 2 1 (a*b) :=
    (l.mul r).weaken (by grind) (by omega) v (mul_nonneg q t)
  have l2 := Size.sum (by grind) l1 s
  have b1 : 2≤B := by grind
  have t1 : Size B 10 1 z := by
    have a : 1*mag z≤B^10*1 := by
      apply d.bound zero_lt_one
      intro n
      have w1 : Moments.partialSum (fun i => mag (f i)) n ≤
          Moments.partialSum (fun i => B^10*w i) n :=
        Count.sum_mono (fun i _ => Residue.bound _ (j i) p g)
      rw [Count.sum_scale] at w1
      rw [Semiring.one_mul]
      exact le_trans w1 (mul_le_mul_of_nonneg_left (k n)
        (High.pow_nn (show 0≤B by grind) 10))
    rw [Semiring.one_mul] at a
    exact a
  rw [e]
  exact Size.sum b1 (l2.up b1 (by omega)) t1

#print axioms SquareSum.bound

end Witness
