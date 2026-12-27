import PrismFrame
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

theorem Frame.C (p : Frame L ρ T φ) (hc : CompleteUnit R) :
    JetCurve (fun t => (T t).C) := curve (p.cos hc p.density).curve
theorem Frame.S (p : Frame L ρ T φ) (hc : CompleteUnit R) :
    JetCurve (fun t => (T t).S) := curve (p.sin hc p.density).curve

theorem combine (hc : CompleteUnit R) (len : b+c=L)
    (p : Frame b ρ T₁ φ₁) (q : Frame c (fun t => ρ (b+t)) T₂ φ₂)
    (z : Frame L ρ T φ) (hr : 0<r) :
    (T r).C.v=(High.fullC (T₁ r) (T₂ r)).v ∧
    (T r).C.d=(High.fullC (T₁ r) (T₂ r)).d ∧
    (T r).S=High.fullS (T₁ r) (T₂ r) := by
  have h (t : R) (ht : 0<t) :=
    compose hc ht p.length len q.density (p.basis _ ht) (q.basis _ ht) (z.basis _ ht)
  exact ⟨(h r hr).1,(z.C hc).first.unique
    (((q.C hc).first.mul (p.C hc).first).add ((q.S hc).first.mul p.flux))
    (fun t a => (h t a).1) hr,
    (z.S hc).agree (((q.C hc).mul (p.S hc)).add ((q.S hc).mul p.back))
      (fun t a => (h t a).2) hr⟩

theorem Frame.offset (p : Frame 1 ρ T φ) (hc : CompleteUnit R) :
    ∃ P, Realizes (shift (coeff (kernel hc p.density).op (mono 0) 1)) P ∧
      ∀ t,0<t → 0<(P t).v ∧ (T t).C.v=1+t*(P t).v ∧ (T t).C.d=(P t).v+t*(P t).d := by
  obtain ⟨_,_,j⟩ := regPair hc p.length p.density
  have h := j.cos.entire (endpoint p.length)
  have v := p.cos hc p.density
  obtain ⟨P,q⟩ := h.offset.realize hc
  have val : ∀ t,0<t → (T t).C.v=1+t*(P t).v := by
    intro t ht
    have y := transferOffset h v.val q.val (le_of_lt ht)
    rw [show coeff (kernel hc p.density).op (mono 0) 1 0=1 from Semiring.pow_zero _] at y
    exact y
  refine ⟨P,q,?_⟩
  intro t ht
  have low := q.val.low (le_of_lt ht)
  have z := c1 (kernel hc p.density) 1 (endpoint p.length)
  unfold shift coeff at low
  unfold Short.Vol.scale at z
  rw [show mono 2 (1:R)=1 by unfold mono; grind] at z
  have d := (p.C hc).first.unique ((Moments.Der.const 1).add
    (Moments.Der.id.mul (curve q.curve).first)) val ht
  exact ⟨by grind,val t ht,by grind⟩

end Prism
