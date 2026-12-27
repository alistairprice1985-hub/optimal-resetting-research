import HighDisk
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

variable {X Y J H M m : R}
variable {P S V W : Nat → R → R}

theorem scaledSide (hr : 0 < r) (rad : X^2 ≤ 9*r)
    (pa : 0 ≤ A) (pos : 0 ≤ a) (bound : X^2*A ≤ 9*r*a) :
    Side r r (9*r) (X^2) (X^2*A) a := by
  have e := mul_nonneg sq_nonneg pa (a:=X^2)
  have := mul_le_mul_of_nonneg_left bound (show 0 ≤ r by grind)
  have := mul_nonneg (show 0 ≤ r by grind) e
  exact ⟨pos,sq_nonneg,rad,e,by grind⟩

/-- Radial estimate for J=|M(z²)| with X=Re z and t=|z|². -/
theorem halfMean (hr : 0 < r) (rad : X^2 ≤ 9*r)
    (ht : 0 ≤ t) (h : t ≤ 9*r)
    (p : Control r P) (s : Control r S) (v : Control r V) (w : Control r W)
    (aa : 0 ≤ A) (bb : 0 ≤ B) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (u : X^2*A ≤ 9*r*a) (l : X^2*B ≤ 9*r*b)
    (val : M = P 0 r+S 0 r*a+V 0 r*b+W 0 r*(r*a*b))
    (tri : J ≤ P 0 t+S 0 t*A+V 0 t*B+W 0 t*(t*A*B)) :
    X^4*J ≤ 2^64*2916000*r^2*M := by
  have it := scaledSide hr rad aa pa u
  have jt := scaledSide hr rad bb pb l
  have tr : X^4*J ≤ P 0 t*(X^2*X^2)+S 0 t*(X^2*A*X^2)+V 0 t*(X^2*B*X^2)+
      W 0 t*(t*(X^2*A)*(X^2*B)) := by
    have := mul_le_mul_of_nonneg_left tri (show 0 ≤ X^4 by have := sq_nonneg (a:=X^2); grind)
    grind
  have j := totalBudget (le_refl r) (by grind) ht (by grind) it jt
    (P₀:=P 0 r) (S₀:=S 0 r) (V₀:=V 0 r) (W₀:=W 0 r) (α:=2^64)
    ⟨p.nn 0 t ht,p.near 0 t ht h⟩ ⟨s.nn 0 t ht,s.near 0 t ht h⟩
    ⟨v.nn 0 t ht,v.near 0 t ht h⟩ ⟨w.nn 0 t ht,w.near 0 t ht h⟩ tr
  rw [←val] at j
  apply (mul_le_mul_iff_of_pos_left hr).mp
  grind

/-- At a point of maximum modulus on the Cauchy circle with radius
    X/4, Y denotes its real part and J the modulus of M. -/
theorem cauchyBound (hx : 0 < X) (hr : 0 < r) (hm : 0 < M) (hw : X ≤ m)
    (hy : X ≤ 2*Y) (hj : 0 ≤ J) (hh : 0 ≤ H)
    (growth : Y^4*J ≤ 2^64*2916000*r^2*M)
    (cauchy : X*(2*m)*H*M ≤ 4*r*J) :
    X^6*H ≤ 2^64*93312000*r^3 := by
  have q := Count.fourth (show 0 ≤ X by grind) hy
  have a := mul_le_mul_of_nonneg_right q hj
  have b := mul_le_mul_of_nonneg_left (show X^4*J ≤ 16*(2^64*2916000*r^2*M) by grind)
    (show 0 ≤ r by grind)
  have c := mul_le_mul_of_nonneg_left cauchy (show 0 ≤ X^4 by have := sq_nonneg (a:=X^2); grind)
  have l := mul_le_mul_of_nonneg_right hw
    (mul_nonneg (pow_nn (show 0 ≤ X by grind) 5) (mul_nonneg hh (show 0 ≤ M by grind)))
  apply (mul_le_mul_iff_of_pos_right hm).mp
  grind

#print axioms halfMean
#print axioms cauchyBound

end High
