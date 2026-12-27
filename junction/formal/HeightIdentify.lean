import HeightGate
import JunctionLinkZero

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments Arbor
namespace Prism.Horizon.Height
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p a b c d e x y z Z r t s w v A B K D H L M q u δ : R} {n i j k : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R} {τ : Nat → R}
variable {P S V W X Y : R → Jet R} {U₀ V₀ W₀ X₀ Y₀ : Jet R}

/-- No nonpositive slope at low level on the early part of the curve.
The derivative is taken from the moment ladder of the medium. -/
theorem rise (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (dp:0<d) (ep:0<e)
    (ml : I w₁ d+c*I w₂ e≤H)
    (bal : 64*e*H≤b*c*I w₁ d) (bal' : 64*d*H≤b*c*I w₂ e)
    (price : 8*s*H*d*e=b*c) (tp:0<t) (ts:t≤s)
    (lo:g.meanTable hc 0 t≤I (I w₀) 1+H) :
    g.meanTable hc 1 t<0 := by
  let a : Short.RI.Segment w₁ d K := ⟨hc,dp,g.floor.2.1,g.ceiling.2.1⟩
  let v : Short.RI.Segment w₂ e K := ⟨hc,ep,g.floor.2.2,g.ceiling.2.2⟩
  obtain ⟨hb,hl,hunit,_,_⟩ := g.lengths
  obtain ⟨C,S,A,B,P,T,V,W,h,j⟩ := regPath hc g.floor.1 hb hl hunit
  obtain ⟨p⟩ := solverExists a
  obtain ⟨q⟩ := solverExists v
  have nn:=le_of_lt tp
  have hx : 0 < (p.model.X t).v := p.rhoPositive nn
  have hy : 0 < (q.model.X t).v := q.rhoPositive nn
  let F:=profile P T V W p.model.X q.model.X
  have ident (r:R) (hr:0<r) : val F r=g.meanTable hc 0 r := by
    have k:=JunctionLink.canonical hc g
    have sol:Mean w₀ w₁ w₂ b c d e r (JunctionLink.physicalMean g hc r):=(k.spatial _ (le_of_lt hr) _).mpr rfl
    rw [←k.positive r hr]
    exact Short.RI.only hc g.floor.1 a v hb hl hunit (le_of_lt hr)
      (Short.RI.solution p q hc hb hl hunit h j (le_of_lt hr)) sol
  have der : Curve F:=j.mean.toCurve.mean j.factors.s.toCurve j.factors.v.toCurve
    j.factors.w.toCurve p.model.smooth q.model.smooth
  have e1:=(unshifted der.diff).unique ((g.solved hc).2 1 0 (by omega)) ident tp
  change (F t).d= -((1:Nat):R)*g.meanTable hc 1 t at e1
  rw [Semiring.natCast_one] at e1
  obtain ⟨i,_,l,_,o,_⟩ := Short.Angle.initial hc h j
  have a₀ := BarrierCap.nondecreasing j.mean.diff hc (le_refl _) tp
    (fun _ t => (j.mean.pos _ t).1)
  change (P 0).v ≤ (P t).v at a₀
  rw [j.regOrigin hc h.full] at a₀
  have a₁ := slopePath hc j.factors.s tp
  have a₂ := slopePath hc j.factors.v tp
  have a₃ := BarrierCap.pathRise hc j.factors.w (le_refl _) tp
  rw [i] at a₁
  rw [l] at a₂
  rw [o] at a₃
  have cap : t*(b*c)*(p.model.X t).v*(q.model.X t).v≤H := by
    have v₁ := mul_le_mul_of_nonneg_right a₁.1 (le_of_lt hx)
    have v₂ := mul_le_mul_of_nonneg_right a₂.1 (le_of_lt hy)
    have v₃ := mul_le_mul_of_nonneg_right a₃ (le_of_lt (mul_pos tp (mul_pos hx hy)))
    have :=mul_pos hl hy
    rw [←ident t tp] at lo
    simp only [val,F,profile,YLow.mean,YLow.add,YLow.interval,YLow.times,YLow.junction,YLow.rate] at lo
    grind
  have up : 0<(F t).d := riseBefore tp ts hl dp ep a.massPositive v.massPositive ml
    price bal bal' hx hy (Fixed.loadLower p nn) (Fixed.loadLower q nn)
    (slopeArm p tp) (slopeArm q tp) a₁.1 a₁.2 a₂.1 a₂.2 a₃
    (j.factors.w.signs t nn).2.1 (j.mean.pos t nn).1 cap
  grind

#print axioms rise

end Prism.Horizon.Height
