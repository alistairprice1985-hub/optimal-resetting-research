import RegFlat
import RegModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

noncomputable def layer (a b K : R) := fun t => 1+(K-1)*(stepAt a t-stepAt b t)

theorem layerBV (a b K L : R) : BV L (layer a b K) :=
  plusBV (fixed 1 L) (scaleBV (K-1) (subBV (stepBV L a) (stepBV L b)))

theorem layerBox (h : a ≤ b) (k : 1 ≤ K) (t : R) :
    1 ≤ layer a b K t ∧ layer a b K t ≤ K := by
  unfold layer stepAt
  split <;> split <;> grind

theorem layerSegment {H : R} (hc : CompleteUnit R) (hl : 0 < L) (h : a ≤ b)
    (k : 1 ≤ K) (m : K ≤ H) : Segment (layer a b K) L H :=
  ⟨hc,hl,⟨ofBV (layerBV _ _ _ _),fun t _ => (layerBox h k t).1⟩,
    fun t _ => le_trans (layerBox h k t).2 m⟩

theorem layerIntegral (hc : CompleteUnit R) (l : Inside L a) (h : Inside L b)
    (p : Reg L f) (K : R) :
    I (wt (layer a b K) f) L=I f L+(K-1)*(I f b-I f a) := by
  have m := (ofBV (stepBV L a)).mul p
  have n := (ofBV (stepBV L b)).mul p
  have e := (ofBV (layerBV a b K L)).mul p
  have hl := endpoint (le_trans l.1 l.2)
  rw [e.equalI (p.add ((m.sub n).scale (K-1))) hc hl
    (by intro t _; unfold layer wt; grind),p.linI (m.sub n) hc _ hl,m.subI n hc hl,
    stepI hc p l,stepI hc p h]
  grind

#print axioms layerIntegral

end Short.RI
