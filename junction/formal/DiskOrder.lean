import DiskHole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f g : R → R} {m : Nat → R → R}

def OrderBound (f : R → R) (a : R) (n : Nat) :=
  ∃ δ C : R, 0 < δ ∧ 0 < C ∧ ∀ b, a < b → b < a+δ →
    (f b)^2 ≤ C*((b-a)^n)^2

theorem meanStep (hc : CompleteUnit R) (d : Moments.Der f g)
    (ha : 0 < a) (e : a < b) (z : f a = 0) :
    ∃ w, a < w ∧ w < b ∧ f b = (b-a)*g w := by
  have t := ((Moments.Der.const (b-a)).mul d).sub
    ((Moments.Der.const (f b)).mul (Moments.Der.id.sub (Moments.Der.const a)))
  obtain ⟨w,l,h,r⟩ := t.rolle hc ha e (by rw [z]; grind) (by grind)
  exact ⟨w,l,h,by grind⟩

theorem firstOrder (h : Moments.Der f g) (p : 0 < a) (e : f a = 0) :
    OrderBound f a 1 := by
  obtain ⟨d,hd,u,b,v⟩ := h a p
  let w := fun t s => g a+s*u t s
  have bw : Bdd w := (Bdd.const _).add (Bdd.rate.mul b)
  obtain ⟨B,hB,wb⟩ := bw.mul bw
  obtain ⟨δ,l,r,t⟩ := smaller hd (zero_lt_one (R:=R))
  refine ⟨δ,B,l,hB,?_⟩
  intro y j k
  have z := (wb 0 (y-a) (by grind) (by grind) (by grind) (by grind)).2
  have q := mul_le_mul_of_nonneg_left z (sq_nonneg (a:=y-a))
  have eq : f y = (y-a)*w 0 (y-a) := by
    have m := v (y-a) (by grind) (by grind)
    rw [show a+(y-a)=y by grind,e] at m
    unfold w; grind
  rw [eq]; grind

theorem raiseOrder (hc : CompleteUnit R) (p : 0 < a) (e : f a = 0)
    (d : Moments.Der f (fun w => c*g w)) (v : OrderBound g a n)
    (pos : 0 < c^2) : OrderBound f a (n+1) := by
  obtain ⟨δ,C,h,k,l⟩ := v
  refine ⟨δ,c^2*C,h,mul_pos pos k,?_⟩
  intro b j u
  obtain ⟨w,y,z,q⟩ := meanStep hc d p j e
  have t := Moments.pow_le (show 0 < w-a by grind) (show w-a ≤ b-a by grind) n
  have nn := High.pow_nn (show 0 ≤ w-a by grind) n
  have m := Count.product nn nn t t
  have k1 := mul_le_mul_of_nonneg_left m (show 0 ≤ C by grind)
  have i : (g w)^2 ≤ C*((b-a)^n)^2 := by have := l w y (by grind); grind
  have := mul_le_mul_of_nonneg_left i (mul_nonneg (sq_nonneg (a:=b-a)) (sq_nonneg (a:=c)))
  rw [q,Semiring.pow_succ (b-a) n]
  grind

theorem finiteOrder (hc : CompleteUnit R) (p : 0 < a) (d : Moments.Ladder m n)
    {j : Nat} (l : j+k+1 ≤ n) (v : ∀ i, i ≤ k → m (j+i) a = 0) :
    OrderBound (m j) a (k+1) := by
  induction k generalizing j with
  | zero => exact firstOrder (d j (by omega)) p (v 0 (by omega))
  | succ k ih =>
    have q := ih (j:=j+1) (by omega) (by
      intro i hi
      rw [show j+1+i=j+(i+1) by omega]
      exact v _ (by omega))
    have pos := square (Moments.cast_pos (R:=R) j)
    exact raiseOrder hc p (v 0 (by omega)) (d j (by omega)) q (by grind)

#print axioms finiteOrder

end DiskProof
