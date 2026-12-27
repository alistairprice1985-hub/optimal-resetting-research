import WitnessRegion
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

variable [Euclidean R] {u : C R} {J : J2 R}

/-- Modal expansions through the second derivative. w gives
    individual summands at a². d is the complex resolvent factor. -/
structure ArmJet (s : R) (z : C R) (J : J2 R) : Prop where
  modes : ∃ (μ w : Nat → R) (d : Nat → C R) (A : R),
    (∀ i, 0<μ i) ∧ (∀ i, 0≤w i) ∧ High.Sum w A ∧ s*A^2 ≤ 1 ∧
    (∀ i, (real (μ i)+z)*d i=real 1) ∧
    let q := fun i => real (μ i+s)*d i
    Limit (fun i => q i*real (w i)) J.value ∧
    Limit (fun i => real (-1)*d i*q i*real (w i)) J.first ∧
    Limit (fun i => real 2*d i*d i*q i*real (w i)) J.second

theorem regionSum {w : Nat → R} {g : Nat → C R} {v : C R}
    (p : 2≤B) (h : ∀ i, 0≤w i) (s : High.Sum w A) (l : A≤B)
    (f : Limit (fun i => g i*real (w i)) v)
    (k : ∀ i, Size B 6 1 (g i)) : Size B 7 1 v := by
  have e : 1*mag v ≤ B^7 := by
    apply f.bound zero_lt_one
    intro n
    have t : Moments.partialSum (fun i => mag (g i*real (w i))) n ≤
        Moments.partialSum (fun i => B^6*w i) n :=
      Count.sum_mono (fun i _ => (k i).wproduct (Size.realWeight (B:=B) (h i)))
    rw [Count.sum_scale] at t
    rw [Semiring.one_mul,Semiring.pow_succ]
    exact le_trans t (mul_le_mul_of_nonneg_left (le_trans (s.1 n) l)
      (High.pow_nn (show 0≤B by grind) 6))
  unfold Size
  rw [Semiring.one_mul] at e
  rw [Semiring.mul_one]
  exact e

theorem armCap (h : Region a Z c u) (l : a^2*A^2≤1) : A≤sizeAt c u := by
  have p := h.positive
  apply sq_le (by grind)
  apply (mul_le_mul_iff_of_pos_left (square h.pos)).mp
  have v := h.small
  have q := mul_le_mul_of_nonneg_left h.low.2.2 (sq_nonneg (a:=a))
  have e := mul_le_mul_of_nonneg_right (show 1≤a^2*sizeAt c u by grind)
    (show 0≤sizeAt c u by grind)
  grind

theorem promote (p : 2≤B) (l : Size B n 1 u) (e : n≤20) : Size (B^20) 1 1 u := by
  have t := l.up p e
  exact Size.mk (by unfold Size at t; rw [Semiring.mul_one] at t; exact t)

theorem ArmJet.bound (h : Region a Z c u) (v : ArmJet (a^2) (u*u) J) :
    Bounded (sizeAt c u^20) 1 J := by
  obtain ⟨μ,w,d,A,p,k,y,b,z,zero,one,two⟩ := v.modes
  have l := h.positive
  have mass := armCap h b
  have q := fun i => h.inverse (p i) (z i)
  have neg : Size (sizeAt c u) 1 1 (real (-1)) := Size.mk (by
    have h1 := magSq (real (-1:R))
    rw [realRe,realIm] at h1
    exact le_trans (sq_le zero_le_one (by rw [h1]; grind)) (by grind))
  refine ⟨promote l (regionSum l k y mass zero ?_) (by omega),
    promote l (regionSum l k y mass one ?_) (by omega),
    promote l (regionSum l k y mass two ?_) (by omega)⟩
  · intro i; exact (q i).1.up l (by omega)
  · intro i; exact ((neg.times (q i).2).times (q i).1).up l (by omega)
  intro i
  exact (((Size.two l).times (q i).2).times (q i).2).times (q i).1

#print axioms ArmJet.bound

end Witness
