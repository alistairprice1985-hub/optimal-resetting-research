import SkylineBound
import SkylineLoad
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
open Bridge DiskProof
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}
variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀


theorem Physical.meanAt (hc : CompleteUnit R) (i : 0<t) :
    m 0 t=(P t).v+(T t).S.v*(U t).v+
      ((High.via (T₁ t) (T₂ t)).v+(High.both (T₁ t) (T₂ t)).v*(t*(U t).v))*(V t).v := by
  have a := p₀.jets t i
  rw [←(combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path i).2.2] at a
  exact congrArg Jet.v a

theorem Physical.skyFormula (hc : CompleteUnit R) (hk : 0<K)
    (p : ∀ x,0<x → (p₁ (real x)).re=1*(P (K⁻¹*x)).v)
    (s : ∀ x,0<x → (s₁ (real x)).re=K*(T (K⁻¹*x)).S.v)
    (v : ∀ x,0<x → (v₁ (real x)).re=K*(High.via (T₁ (K⁻¹*x)) (T₂ (K⁻¹*x))).v)
    (w : ∀ x,0<x → (w₃ (real x)).re=K*(High.both (T₁ (K⁻¹*x)) (T₂ (K⁻¹*x))).v) :
    Formula K m U V p₁ s₁ v₁ w₃ := by
  intro x i
  rw [p₀.meanAt hc (mul_pos (inv_pos_iff.mpr hk) i),p x i,s x i,v x i,w x i,←quantities hk]
  rw [←Semiring.mul_assoc K K⁻¹ x,Field.mul_inv_cancel (show K≠0 by grind), Semiring.one_mul]
  grind

theorem Physical.rising (hc : CompleteUnit R) (hk : 0<K) (ht : 0<t) (l : t≤r)
    (p : Line P p₁) (s : Line (fun t => (T t).S) s₁)
    (v : Line (fun t => High.via (T₁ t) (T₂ t)) v₁)
    (w : Line (fun t => High.both (T₁ t) (T₂ t)) w₃) :
    t*m 0 t≤r*m 0 r := by
  have h := le_of_lt ht
  obtain ⟨a,b⟩ := p₀.behind.rising hk ht l
  obtain ⟨c,d⟩ := p₀.other.rising hk ht l
  have y := YLow.product (p.nn _ h) h (p.mono _ _ h l) l
  have z := YLow.product (s.nn _ h) a (s.mono _ _ h l) b
  have j := YLow.product (v.nn _ h) c (v.mono _ _ h l) d
  have k := YLow.product (w.nn _ h) (mul_nonneg a c) (w.mono _ _ h l) (YLow.product a c b d)
  rw [p₀.meanAt hc ht,p₀.meanAt hc (lt_of_lt_of_le ht l)]
  grind

#print axioms Physical.rising

end Prism
