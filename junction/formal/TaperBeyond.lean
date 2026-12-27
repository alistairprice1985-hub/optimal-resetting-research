import TaperGuards
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

theorem highRate (g : Growth n H s D d t h B)
    (v : 1<x) (eq : B*r=x^2-1) (cost : 10000*(n:R)<d*x) :
    2≤x ∧ 400*charge t n<r := by
  have l:=g.big
  have u:=g.tiny
  have k:=g.dp
  have w:=mul_le_mul_of_nonneg_right (show d≤1 by grind) (show 0≤x by grind)
  have j : 0<10000*(n:R) := by grind
  have a:=mul_lt_mul_of_pos_left cost j
  have b:=mul_lt_mul_of_pos_right cost (lt_trans j cost)
  have h₀ : d^2≤1 := by
    have :=mulWeak (le_of_lt k) (le_of_lt k) (show d≤1 by grind) (show d≤1 by grind)
    grind
  have p:=g.n_sq
  have z : 400*2048*(n:R)^2<d^2*(x^2-1) := by grind
  have r₀ : t*(d^2*(x^2-1))=r := by
    rw [←eq,show t*(d^2*(B*r))=B*t*d^2*r by grind,g.energy,Semiring.one_mul]
  have :=mul_lt_mul_of_pos_left z g.tp
  unfold charge;grind

theorem tailLarge (i : 0<b) (j : 0<B) (_hr : 0<r) (eq : B*r=x^2-1)
    (l : 1≤L) (e : 1+24*B^2/b≤L^2) (u : L<x) : 24*B<b*r := by
  have k:=lt_of_le_of_lt l u
  have m:=mul_lt_mul_of_pos_left u (show 0<x by grind)
  have n:=mul_lt_mul_of_pos_right u (show 0<L by grind)
  have d : 24*B^2/b<B*r := by grind
  have p:=mul_lt_mul_of_pos_right d i
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one] at p
  exact (mul_lt_mul_iff_of_pos_left j).mp (by grind)

theorem far (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (z : Measured b c B C₀ S₀ Y₀ f q M₀) (i : 0<b)
    (hr : 0<r) (big : 24*B<b*r) : B<b*M₀ r := by
  have u:=le_of_lt hr
  obtain ⟨_,l,j,k,v⟩:=pathEst path i u
  have a:=z.left _ u
  have w:=z.right _ u
  have j₀ :=mul_nonneg (show 0≤S₀ r 1 by grind) a
  have v₀ :=mul_nonneg (show 0≤vertical b c C₀ Y₀ r by grind) w
  have t :=mul_nonneg (mul_nonneg (show 0≤joint b c S₀ Y₀ r by grind) a) w
  have d:=mul_lt_mul_of_pos_right big hr
  have e:=mul_le_mul_of_nonneg_left l (le_of_lt i)
  have h:=z.clock r u
  unfold poly at h
  apply (mul_lt_mul_iff_of_pos_right hr).mp
  grind (ematch := 0)

#print axioms far

end Optical.Taper
