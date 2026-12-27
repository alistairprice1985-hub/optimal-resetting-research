import PreciseCount
import FixedGlobal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.PositionCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y W δ ε ρ u α q : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon Precision BarrierCap JunctionLink
variable {w₀ w₁ w₂ : R → R} {f:R→R}

/-- A short-arm budget, used both to freeze one response and to bound
    the number of poles. If neither arm fits the budget, the last
    condition supplies a lower-frequency anchor for global minima. -/
def Alternative (b c d e A:R) (w₁ w₂:R→R) : Prop :=
  (d*I w₁ d≤A ∨ e*I w₂ e≤A) ∨
  (64*d*I w₁ d≤b*c*I w₂ e ∧ 64*c*e*I w₂ e≤b*c*I w₁ d ∧
  ∃ s, 0<s ∧ 8*s*(I w₁ d+c*I w₂ e)*d*e=b*c ∧ 1≤s*A)

theorem split (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K)
    (bp:0<b) (xd:0<d) (xe:0<e) (u:d≤W) (v:e≤W)
    (h:64*K*W*d*e≤b*c*A) : Alternative b c d e A w₁ w₂ := by
  let d₀ : Segment w₁ d K := ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩
  let e₀ : Segment w₂ e K := ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩
  obtain ⟨_,cp,l,_,_⟩:=g.lengths
  have bc:=mul_pos bp cp
  have i : 0<I w₁ d:=d₀.massPositive
  have j : 0<I w₂ e:=e₀.massPositive
  have k:=le_trans zero_le_one g.bound
  by_cases a:d*I w₁ d≤A
  · exact Or.inl (Or.inl a)
  by_cases z:e*I w₂ e≤A
  · exact Or.inl (Or.inr z)
  have x:I w₁ d≤W*K:=le_trans d₀.massBounds.2 (mul_le_mul_of_nonneg_right u k)
  have y:I w₂ e≤W*K:=le_trans e₀.massBounds.2 (mul_le_mul_of_nonneg_right v k)
  have l₁:=mul_le_mul_of_nonneg_right x (le_of_lt (mul_pos xd xe))
  have l₂:=mul_le_mul_of_nonneg_right (le_trans
    (show c*I w₂ e≤I w₂ e by
      have :=mul_le_mul_of_nonneg_right (show c≤1 by grind) (le_of_lt j)
      grind) y) (le_of_lt (mul_pos xd xe))
  right
  refine ⟨?_,?_,?_⟩
  · have :=mul_le_mul_of_nonneg_left (show A≤e*I w₂ e by grind) (le_of_lt bc)
    apply (mul_le_mul_iff_of_pos_right xe).mp
    grind
  · have :=mul_le_mul_of_nonneg_left (show A≤d*I w₁ d by grind) (le_of_lt bc)
    apply (mul_le_mul_iff_of_pos_right xd).mp
    grind
  let m:=I w₁ d+c*I w₂ e
  have mp:0<m:=by have :=mul_pos cp j;unfold m;grind
  have hp:0<8*m*d*e:=by have :=mul_pos (mul_pos mp xd) xe;grind
  let s:=b*c*(8*m*d*e)⁻¹
  have sp:0<s:=mul_pos bc (inv_pos_iff.mpr hp)
  have sc:8*s*m*d*e=b*c:=by
    have e:s*(8*m*d*e)=b*c:=by
      unfold s
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
    grind
  refine ⟨s,sp,sc,?_⟩
  have m₀:8*m*d*e≤b*c*A:=by unfold m;grind
  apply (mul_le_mul_iff_of_pos_right bc).mp
  have r:=mul_le_mul_of_nonneg_left m₀ (le_of_lt sp)
  calc
    1*(b*c)=s*(8*m*d*e) := by grind
    _≤s*(b*c*A):=r
    _=s*A*(b*c):=by grind
#print axioms split
end Prism.PositionCap
