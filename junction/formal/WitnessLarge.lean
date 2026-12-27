import WitnessCauchy
import WitnessStable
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

variable [Euclidean R] {f : Map R} {a' : SeqR R}

structure Wide (s : R) (N : Nat) (a : SeqR R) (B : R) : Prop where
  chart : ∃ f, Coefficients f s N a ∧ On s (12*s) f ∧ Uniform s (12*s) B f

def offset (a : SeqR R) : SeqR R
  | 0 => a 0-1
  | n+1 => a (n+1)

def CloseOne (s : R) (N : Nat) (a : SeqR R) :=
  ∃ B, 16*B ≤ 1 ∧ Wide s N (offset a) B

theorem Wide.bound (h : Wide s N a' B) (hc : CompleteUnit R) (hs : 0 < s) :
    ∃ t : R, 0<t ∧ 3*t=2 ∧ 0 ≤ B ∧ (∀ i, i≤N → Abs (a' i) (B*t^i)) := by
  obtain ⟨f,c,l,u⟩ := h.chart
  let t := 2*(3:R)⁻¹
  have e : 3*t=2 := by
    have := Field.mul_inv_cancel (show (3:R)≠0 by grind)
    unfold t
    grind
  exact ⟨t,by grind,e,le_trans (magNN _) (centerSize u),
    c.cauchy hc hs (by grind) l u (show 12*s*t=8*s by
      rw [show 12*s*t=4*s*(3*t) by grind,e]; grind)⟩

theorem Wide.small (h : Wide s N a' B) (hc : CompleteUnit R) (hs : 0 < s) :
    Small a' N B := by
  obtain ⟨t,p,e,l,v⟩ := h.bound hc hs
  intro i hi
  have q := Moments.pow_le p (show t ≤ 1 by grind) i
  rw [Semiring.one_pow] at q
  exact (v i hi).up (by have := mul_le_mul_of_nonneg_left q l; grind)

theorem CloseOne.stable (h : CloseOne s N a') (hc : CompleteUnit R) (hs : 0 < s) :
    Stable a' N := by
  obtain ⟨B,l,w⟩ := h
  obtain ⟨t,p,e,z,v⟩ := w.bound hc hs
  have u := v 0 (by omega)
  rw [offset,Semiring.pow_zero,Semiring.mul_one] at u
  unfold Abs at u
  refine ⟨by grind,fun i => B*t^i,?_,?_⟩
  · intro i hi
    have a := v (i+1) hi
    rw [offset,Semiring.pow_succ] at a
    have := mul_le_mul_of_nonneg_left (show t ≤ 1 by grind)
      (mul_nonneg z (High.pow_nn (le_of_lt p) i))
    exact a.up (by grind)
  intro i hi
  rw [Count.sum_scale]
  obtain ⟨l1,l2⟩ := geom (le_of_lt p) (by grind) i
  exact ⟨mul_nonneg z l1,by have := mul_le_mul_of_nonneg_left l2 z; grind⟩

#print axioms CloseOne.stable

end Witness
