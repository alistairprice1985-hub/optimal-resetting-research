import ArborMajor
import ArborRemainder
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

variable {U V W H J : Tree R} {P Q : Nat → Tree R}

theorem Series.bound (p : Series c b d e s W P Q) (hc : CompleteUnit R)
    (hs : 0<s) (i : Nat) : BelowMax c b d e (s⁻¹^i) (P i) := by
  induction i with
  | zero =>
    rw [p.seed,Semiring.pow_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> intro x hx <;> dsimp only [cap,dist,unit] <;> grind
  | succ i ih =>
    refine (p.eqn i).major hc hs (le_of_lt (Moments.power_pos (inv_pos_iff.mpr hs) _)) ?_
    rw [Semiring.pow_succ,CommSemiring.mul_comm (s⁻¹^i),←Semiring.mul_assoc,
      Field.mul_inv_cancel (by grind),Semiring.one_mul]
    exact ih

theorem Series.nn (p : Series c b d e s W P Q) (hc : CompleteUnit R)
    (hs : 0<s) (i : Nat) : Each c b d e (P i) :=
  (p.current i).1.positive hc hs (p.current i).2 i (by omega)

def Boxed (c b d e A : R) (U : Tree R) :=
  Each c b d e U ∧ BelowMax c b d e A U

theorem edgeSource
    (m : Nonneg L (remainder t a F G f)) (h : Nonneg L (dist (B*t^2) (remainder t a F G f)))
    (r : Nonneg L g) (v : Nonneg L (dist A g)) (k : 0≤a+1)
    (q : B+(a+1)*A≤D) : Nonneg L (source t a F G f g) ∧
      Nonneg L (dist (D*t^2) (source t a F G f g)) := by
  constructor
  · intro x hx
    have := m x hx
    have := mul_nonneg (mul_nonneg k (sq_nonneg (a:=t))) (r x hx)
    unfold source
    grind
  intro x hx
  have := mul_nonneg (mul_nonneg k (sq_nonneg (a:=t))) (v x hx)
  have := mul_le_mul_of_nonneg_right q (sq_nonneg (a:=t))
  have := h x hx
  unfold dist source at *
  grind

theorem Boxed.add (m : Boxed c b d e (B*t^2) (remT t a U V H))
    (r : Boxed c b d e A J) (k : 0≤a+1) (q : B+(a+1)*A≤D) :
    Boxed c b d e (D*t^2) (srcT t a U V H J) := by
  obtain ⟨⟨x,y,z,w⟩,l,i,j,s⟩ := m
  obtain ⟨⟨x',y',z',w'⟩,l',i',j',s'⟩ := r
  have u := edgeSource x l x' l' k q
  have v := edgeSource y i y' i' k q
  have w1 := edgeSource z j z' j' k q
  have w2 := edgeSource w s w' s' k q
  exact ⟨⟨u.1,v.1,w1.1,w2.1⟩,u.2,v.2,w1.2,w2.2⟩

#print axioms Boxed.add

end Arbor
