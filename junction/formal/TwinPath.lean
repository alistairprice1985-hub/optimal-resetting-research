import TwinData
import RobustFactors
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}
open YLow Short.RI Short.Vol Optical.Taper
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R} {hc : CompleteUnit R}


theorem precise {σ₀ : Density L f} (p : Pair (kernel hc σ₀) C₀ S₀)
    (flat : ∀ x, Inside L x → f x=1)
    (l : 0≤r) (m : 10000000*r≤1) (a : Inside L x) (b₀ : x≤1) :
    0≤C₀ r x ∧ 100000*C₀ r x≤100001 ∧
    0≤S₀ r x ∧ 100000*S₀ r x≤100001*x := by
  obtain ⟨_⟩ := Bridge.metric hc
  obtain ⟨u,v,d,e,A₀,B₀,U₀,V₀⟩ := frame (le_trans a.1 a.2) p l
  have c₀ (t:R) (i:Inside L t) := le_trans zero_le_one (cosDown p l i)
  have s₀ (t:R) (i:Inside L t) := le_trans i.1 (sinDown p l i).1
  have y := Robust.strand d flat c₀ (by grind) l a b₀
  have z := Robust.strand e flat s₀ (by grind) l a b₀
  rw [A₀,U₀] at y
  rw [B₀,V₀] at z
  have j (f : R) (h : 0≤f) : 10000000*(x*r*f)≤f := by
    have := mul_le_mul_of_nonneg_right m h
    have := mul_le_mul_of_nonneg_right b₀ (mul_nonneg l h);grind
  have := j _ (c₀ _ a);have := j _ (s₀ _ a)
  have := c₀ _ a;have := s₀ _ a
  exact ⟨c₀ _ a,by grind,s₀ _ a,by grind⟩

theorem panel (d₀ : Robust.Route hc b b C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀) :
    Panel (fun v => (P₀ (rate v)).v) (fun v => (T₀ (rate v)).v)
      (fun v => 2*(V₀ (rate v)).v) (fun v => 4*(W₀ (rate v)).v) := by
  have j := d₀.unit
  have i := d₀.first
  have o : 4*(b*b)=1 := by rw [show 4*(b*b)=(b+b)^2 by grind,j];grind
  refine ⟨fun v _ => (d₀.bounds (rateNonneg v)).origin,?_,?_⟩
  · intro v _
    have h := d₀.bounds (rateNonneg v)
    have := h.bend; have := h.cross
    exact ⟨h.path,by grind,by grind⟩
  intro v l u
  let r := rate v
  have z : 0<r := ratePos l
  have t : 10000000*r≤1 := under (le_of_lt l) u
  have p := d₀.path
  have k := le_of_lt z
  obtain ⟨_,_,_,w⟩ := precise p.full (fun _ _ => rfl) k t (endpoint zero_le_one) (le_refl _)
  obtain ⟨s₁,j₁,s₂,j₂⟩ := precise p.full (fun _ _ => rfl) k t
    (show Inside 1 b from ⟨le_of_lt i,by grind⟩) (by grind)
  obtain ⟨_,_,s₃,j₃⟩ := precise p.suffix (fun _ _ => rfl) k t
    (endpoint (le_of_lt i)) (by grind)
  have t₁ := mul (show 0≤100000*C₀ r b by grind) (show 0≤100000*Y₀ r b by grind) j₁ j₃
  have t₂ := mul (show 0≤100000*S₀ r b by grind) (show 0≤100000*Y₀ r b by grind) j₂ j₃
  obtain ⟨_,e₁,e₂,e₃⟩ := d₀.match₀.identify _ k
  refine ⟨((d₀.bounds k).low z (by grind)).1,?_,?_,?_⟩
  · change 10000*(T₀ r).v≤10001;rw [←e₁];grind
  · change 10000*(2*(V₀ r).v)≤10001;rw [e₂];grind
  · change 10000*(4*(W₀ r).v)≤10001;rw [e₃];grind
#print axioms panel
end Twin
