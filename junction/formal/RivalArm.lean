import BarrierCapArm
import PrismEnergy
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

/-- Uniform and mass bounds at a reflecting endpoint. A missing arm
    presents zero load and satisfies both. -/
theorem arm (hc : CompleteUnit R) (d₀ : 0≤d) (h : Density d w)
    (u : ∀ x,Inside d x → w x≤K) (k : 0<K) (hr : 0<r)
    (p : Leaf w d r 0 y x) :
    ∃ t, x=t*y ∧ 0≤t ∧ t≤r*K*d ∧ t^2≤r*K := by
  by_cases z : d=0
  · subst d
    obtain ⟨_,_,_,_,a,b⟩:=p
    have := mul_pos hr k
    exact ⟨0,by grind⟩
  let a : Short.RI.Segment w d K := ⟨hc,by grind,h,u⟩
  obtain ⟨m⟩ := solverExists a
  have e := m.force (le_of_lt hr) p
  have i := ((BarrierCap.solverCap m).capped _ (le_of_lt hr)).1
  change m.model.rho r≤m.model.mass at i
  rw [m.atZero] at i
  have j := le_trans i a.massBounds.2
  have q := mul_le_mul_of_nonneg_left j (le_of_lt hr)
  have h₀ := mul_nonneg (le_of_lt hr) (m.model.tail (le_of_lt hr)).nn
  obtain ⟨f,v,l,ℓ,n⟩ := m.traces (le_of_lt hr)
  have s := forceEnergy hc h u d₀ hr (homogeneousEdge v) l ℓ
  exact ⟨_,e,h₀,by grind,by rw [←n];grind⟩

#print axioms arm
end Rival
end Prism.JunctionLink
