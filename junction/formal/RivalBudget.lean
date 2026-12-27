import RivalPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism.JunctionLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r t s u v A B K D L M X Y α β : R}
variable {F G f g ρ w w₀ w₁ w₂ : R → R}

namespace Rival

theorem applyLoad (i : x=u) (j : y-v=t*u) :
    x^2+y^2≤2*(1+t^2)*(u^2+v^2) := by
  rw [i,show y=v+t*u by grind]
  have := sq_nonneg (a:=u)
  have := sq_nonneg (a:=v-t*u)
  have := sq_nonneg (a:=t*v)
  grind

theorem combine (i : u^2+v^2≤16*(1+α^2)) (j : x=u) (k : y-v=β*u)
    (h : A^2+B^2≤16*(x^2+y^2)) :
    A^2≤512*(1+α^2)*(1+β^2) := by
  have q := applyLoad j k
  have s := sq_nonneg (a:=B)
  have z := sq_nonneg (a:=β)
  have := mul_le_mul_of_nonneg_left i (show 0≤1+β^2 by grind)
  grind

theorem factor (i : d≤L) (j : 0≤a) (h : a≤r*K*d) (u : 0<r*K)
    (eq : r*(K*L)=1) : 1+a^2≤2 := by
  have := mul_le_mul_of_nonneg_left i (le_of_lt u)
  have := DiskProof.powWeak j (show a≤1 by grind) 2
  grind

theorem pack (l : 0<L) (ll : L≤1) (i : 1+a^2≤2) (j : b^2≤r*K)
    (eq : r*(K*L)=1) : L*(1+a^2)*(1+b^2)≤4 := by
  have := mul_le_mul_of_nonneg_left j (le_of_lt l)
  have k : L*(1+b^2)≤2 := by grind
  have z := sq_nonneg (a:=a)
  have := mul_le_mul_of_nonneg_left k (show 0≤1+a^2 by grind)
  grind

theorem charge (a₁ : 0≤a) (a₂ : a≤r*K*d) (a₃ : a^2≤r*K)
    (b₁ : 0≤b) (b₂ : b≤r*K*e) (b₃ : b^2≤r*K)
    (i : d≤L ∨ e≤L) (l : 0<L) (ll : L≤1) (u : 0<r*K)
    (eq : r*(K*L)=1) : L*(1+a^2)*(1+b^2)≤4 := by
  rcases i with i | i
  · exact pack l ll (factor i a₁ a₂ u eq) b₃ eq
  have := pack l ll (factor i b₁ b₂ u eq) a₃ eq
  grind

theorem drop (l : 0<L) (j : 0≤r*M) (eq : r*(K*L)=1)
    (i : (1+r*M)^2≤512*(1+a^2)*(1+b^2)) (q : L*(1+a^2)*(1+b^2)≤4) :
    M^2≤2048*K^2*L := by
  have k := mul_le_mul_of_nonneg_left i (le_of_lt l)
  have h := mul_nonneg (le_of_lt l) j
  have b : L*(r*M)^2≤2048 := by grind
  have z := mul_le_mul_of_nonneg_right b (sq_nonneg (a:=K*L))
  rw [show L*(r*M)^2*(K*L)^2=L*(r*(K*L))^2*M^2 by grind,eq] at z
  apply (mul_le_mul_iff_of_pos_left l).mp
  grind

#print axioms combine
#print axioms charge
#print axioms drop
end Rival
end Prism.JunctionLink
