import PrismLarge
import PrismThreshold
import PrismCoefficients
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem Frame.small (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (k : 0<K) (y : L≤1) (u : ∀ x,Inside L x → ρ x≤K) : 5*φ K⁻¹≤1 := by
  by_cases l : L=0
  · rw [(p.point l _ (inv_pos_iff.mpr k)).1]; grind
  let κ := kernel hc p.density
  let a := coeff κ.op (mono 1) L
  have v : ∀ i,0≤a i := fun i => nn (κ.op.poly 1) (powerNN L 1) i _ (endpoint p.length)
  have e (i : Nat) : 6*K⁻¹*a (i+1)≤a i := by
    apply (mul_le_mul_iff_of_pos_left k).mp
    rw [←Semiring.mul_assoc,CommSemiring.mul_comm 6,←Semiring.mul_assoc,
      Field.mul_inv_cancel (show K≠0 by grind),Semiring.one_mul]
    exact ratio (κ:=κ) u p.length y (by grind) (by
      simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind) _
  have r := inv_pos_iff.mpr k
  have h := upperSeries (p.sin hc p.density) r v e
  apply (mul_le_mul_iff_of_pos_right (p.sinPos hc (by have := p.length; grind) r)).mp
  rw [Semiring.mul_assoc,←p.scale _ r,Semiring.one_mul,←Semiring.mul_assoc]
  exact h

theorem crossing (hc : CompleteUnit R) (k : 1≤K) (j : b+c=1)
    (u : ∀ x, Inside 1 x → ρ x≤K)
    (p : Frame b ρ T₁ φ₁) (q : Frame c (fun t => ρ (b+t)) T₂ φ₂) :
    ∃ r,0<r ∧ 1≤K*r ∧ r≤288 ∧ 2*(φ₁ r+φ₂ r)=3 ∧
      ∀ s,r≤s → 3≤2*(φ₁ s+φ₂ s) := by
  have b₀ := p.length
  have c₀ := q.length
  have h := p.small hc (show 0<K by grind) (by grind)
    (fun _ a => u _ ⟨a.1,by have := a.2; grind⟩)
  have l := q.small hc (show 0<K by grind) (by grind)
    (fun _ a => u _ ⟨by have := a.1; grind,by have := a.2; grind⟩)
  obtain ⟨f,g⟩ := p.smooth
  obtain ⟨v,w⟩ := q.smooth
  apply last hc k (g.add w) (by grind)
  intro t i
  by_cases y : 1≤2*b
  · have := p.huge hc y i
    have := q.nonneg hc (show 0<t by grind)
    grind
  have := q.huge hc (by grind) i
  have := p.nonneg hc (show 0<t by grind)
  grind

#print axioms crossing

end Prism
