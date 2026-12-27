import RivalZeroCost
import RivalZeroPath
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

/-- At zero the total time remains below the chosen optical level. -/
theorem rivalZero (hc : CompleteUnit R) (g : Medium (fun _ => 1) w₁ w₂ b c L L K)
    (lp : 0<L) (bp : 0<b) (tiny : 10^96*L < (b*c)^4)
    (large : 1≤K*L) (price : K*(b*c)^2≤10^42*B) (pos : 0<B) :
    physicalMean g hc 0 < B := by
  obtain ⟨_,cp,e,_,_⟩:= g.lengths
  have k : 0<K := (mul_lt_mul_iff_of_pos_right lp).mp (by grind)
  have top : b*c≤1 := by
    have := mul_le_mul_of_nonneg_right (show b≤1 by grind) (le_of_lt cp)
    grind
  have y := (RivalZero.price (mul_pos bp cp) top k lp tiny price pos).2
  have a : Short.RI.Segment w₁ L K := ⟨hc,lp,g.floor.2.1,g.ceiling.2.1⟩
  have v : Short.RI.Segment w₂ L K := ⟨hc,lp,g.floor.2.2,g.ceiling.2.2⟩
  have h₁ : I w₁ L≤L*K := a.massBounds.2
  have h₂ : I w₂ L≤L*K := v.massBounds.2
  have m := mul_le_mul_of_nonneg_right (show c≤1 by grind)
    (show 0≤I w₂ L by exact le_of_lt v.massPositive)
  rw [(canonical hc g).origin]
  have := RivalZero.unitPath hc
  grind

/-- At every positive rate with two sufficiently large actual loads,
    their product outweighs the loss of both zero-rate masses. -/
theorem rivalRise (hc : CompleteUnit R) (g : Medium (fun _ => 1) w₁ w₂ b c L L K)
    (lp : 0<L) (bp : 0<b) (tiny : 10^96*L < (b*c)^4)
    (large : 1≤K*L) (price : K*(b*c)^2≤10^42*B) (pos : 0<B)
    {s₁ : Short.RI.Segment w₁ L K} {s₂ : Short.RI.Segment w₂ L K}
    (p : Solver s₁) (q : Solver s₂)
    (hr : 0<r) (xp : 0<X) (eq : 10^14*X=L)
    (i : 4*X*B≤p.model.rho r) (j : 4*X*B≤q.model.rho r) :
    physicalMean g hc 0 < physicalMean g hc r := by
  obtain ⟨_,cp,e,_,_⟩:= g.lengths
  have k : 0<K := (mul_lt_mul_iff_of_pos_right lp).mp (by grind)
  have top : b*c≤1 := by
    have := mul_le_mul_of_nonneg_right (show b≤1 by grind) (le_of_lt cp)
    grind
  have bc := mul_pos bp cp
  have y := (RivalZero.price bc top k lp tiny price pos).1
  have l := le_of_lt hr
  have n : I w₁ L+c*I w₂ L<p.model.rho r+c*q.model.rho r+
      r*(b*c)*p.model.rho r*q.model.rho r :=
    RivalZero.rise cp (by grind) s₁.massPositive s₂.massPositive lp hr bc
      (p.rhoPositive l) (q.rhoPositive l)
      (Horizon.Fixed.loadLower p l) (Horizon.Fixed.loadLower q l)
      (RivalZero.cover y bc k xp eq s₁.massBounds.2 j)
      (RivalZero.cover y bc k xp eq s₂.massBounds.2 i)
  have h := RivalZero.floor hc g p q hr
  rw [(canonical hc g).origin]
  grind

theorem rivalStart (hc : CompleteUnit R) (g : Medium (fun _ => 1) w₁ w₂ b c L L K)
    (lp : 0<L) (bp : 0<b) (tiny : 10^96*L < (b*c)^4)
    (large : 1≤K*L) (price : K*(b*c)^2≤10^42*B) (pos : 0<B)
    {s₁ : Short.RI.Segment w₁ L K} {s₂ : Short.RI.Segment w₂ L K}
    (p : Solver s₁) (q : Solver s₂)
    (xp : 0<X) (eq : 10^14*X=L) :
    physicalMean g hc 0 < B ∧ ∀ r, 0<r → 4*X*B≤p.model.rho r → 4*X*B≤q.model.rho r →
      physicalMean g hc 0 < physicalMean g hc r :=
  ⟨rivalZero hc g lp bp tiny large price pos,
    fun _ r i j=>rivalRise hc g lp bp tiny large price pos p q r xp eq i j⟩

#print axioms rivalZero
#print axioms rivalRise
#print axioms rivalStart
end Prism.JunctionLink
