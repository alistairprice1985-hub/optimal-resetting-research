import ArborPhysical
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

def Allowed (L K : R) (k : Nat) := L≤2^k ∨ K≤(2^k)^2

theorem scaleCut (h : 1≤K) (e : α*s=1) : α*K*(K⁻¹*s)=1 := by
  have t := Field.mul_inv_cancel (show K≠0 by grind)
  rw [←Semiring.mul_assoc,Semiring.mul_assoc α,t,Semiring.mul_one,e]

theorem capX (h : 1≤K) (_p : 0<s)
    (e : 32000*s=1 ∨ 1024000*s=1) (q : Allowed L K k)
    (r : X≤L) (j : (K⁻¹*s)*X^2≤16) : 1+X≤2^(k+13) := by
  have y := High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le k)
  rw [Semiring.pow_zero] at y
  rw [Semiring.pow_add,show (2:R)^13=8192 by grind]
  rcases q with u|u
  · grind
  have g := mul_le_mul_of_nonneg_left j (show 0≤K by grind)
  have z := Field.mul_inv_cancel (show K≠0 by grind)
  rw [←Semiring.mul_assoc,←Semiring.mul_assoc,z,Semiring.one_mul] at g
  have t : 1≤1024000*s := by rcases e with t|t <;> grind
  have := mul_le_mul_of_nonneg_right t (sq_nonneg (a:=X))
  have v := sq_nonneg (a:=(2:R)^k)
  by_cases l : 4096*2^k<X
  · have := mul_pos (show 0<X-4096*2^k by grind) (show 0<X+4096*2^k by grind)
    grind
  grind

theorem Mode.up (a : Mode L s ρ) (l : s≤t) : Mode L t ρ := by
  obtain ⟨μ,f,g,x,o,d⟩ := a
  exact ⟨μ,f,g,x,le_trans o l,d⟩

theorem cutPos (p : 1≤K) (v : 32000*K*t=1) : 0<t := by
  by_cases j : 0<t
  · exact j
  have := mul_nonneg (show 0≤K by grind) (show 0≤ -t by grind)
  grind

theorem lowScale (p : 1≤K) (v : 32000*K*t=1)
    (e : 32000*s=1 ∨ 1024000*s=1) : K⁻¹*s≤t := by
  apply (mul_le_mul_iff_of_pos_left (show 0<32000*K by grind)).mp
  rw [v]
  rcases e with h|h
  · rw [scaleCut p h]; exact le_refl _
  have := scaleCut p h
  grind

#print axioms capX

end Arbor
