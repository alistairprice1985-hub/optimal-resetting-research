import RegFlat
import RegBasis
import BandLoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open Cr
theorem kernelBV (L x : R) : BV L (low x) := by
  apply BV.mono
  intro i j _ l _
  exact Band.lowInc (le_refl _) l

/-- The Green operator and the min-kernel response are the same,
including when the matching point lies inside a speed jump. -/
theorem Segment.point (p : Segment w L K) (X : Test L) (h : Inside L x) :
    I (wt w (fun t => low x t*X.val t)) L=(p.green X).val x := by
  have hc := p.complete
  have m := p.tailD X
  have d := Pr.primitive
    (p.speed.variation.mul ((ofBV (kernelBV L x)).mul X.property)) hc
  have q := Pr.affine hc L 0 1
  have v := (p.greenD X).minus (q.product m hc) hc
  have j := d.delta v hc (le_refl _) h.1 h.2 (by
    intro t _ l
    unfold wt flux Cr.low
    split <;> grind)
  have e := d.delta (m.scale hc (-x)) hc h.1 h.2 (le_refl _) (by
    intro t l _
    unfold wt Cr.low
    split <;> grind)
  have z := d.ok.zero hc (le_of_lt p.len)
  rw [p.greenL,z] at j
  rw [p.tailR] at e
  unfold wt at j e ⊢
  grind

def MeasureMatch (L : R) (w : R → R) (J : (R → R) → R) :=
  ∀ f, BV 1 f → J f=I (wt w f) L

theorem Solver.load {p : Segment w L K} (u : Solver p) (hl : L ≤ 1)
    {T : (R → R) → R} (m : MeasureMatch L w T) (hr : 0 ≤ r) (d : Band.Load T r a) :
    a=u.model.rho r := by
  obtain ⟨f,h,l,s⟩ := d
  let X : Test L := ⟨f,(ofBV h).restrict hl⟩
  have q : p.Strong r X one := by
    intro x hx
    have v := s x ⟨hx.1,le_trans hx.2 hl⟩
    rw [m (fun t => Cr.low x t*f t) ((kernelBV 1 x).mul h)] at v
    rw [←p.point X hx]
    exact v
  rw [u.agrees hr X q,←l,m _ h]
  unfold Segment.A
  rw [jsym,oneDot]

#print axioms Solver.load

end Short.RI
