import RegOrigin
import RegSlopes
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {d : Segment w₁ L₁ K₁} {e : Segment w₂ L₂ K₂}
variable {C S A B : R → R → R} {P T V W : R → Jet R}
variable {σ : Density 1 w}

theorem convertMean (hr : 0 < r) (h : Tree w w₁ w₂ b c L₁ L₂ r 0 1 (1+r*m)) :
    Mean w w₁ w₂ b c L₁ L₂ r m := by
  have i := Field.inv_mul_cancel (a:=r) (by grind)
  have q := h.map (s:=-r⁻¹) (q:=r⁻¹) (e:=1) (by grind)
  rw [show -r⁻¹+r⁻¹*1=0 by grind,show -r⁻¹+r⁻¹*(1+r*m)=m by grind] at q
  exact q


theorem positiveMean (p : Solver d) (q : Solver e)
    (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (h : Path b c (kernel hc σ) (kernel hc (regSuffix σ hb unit)) C S A B)
    (z : Matches b c C S B P T V W) (hr : 0 < r) :
    Mean w w₁ w₂ b c L₁ L₂ r (val (profile P T V W p.model.X q.model.X) r) := by
  have l := le_of_lt hr
  obtain ⟨u,v,a,j,t,i,k,m⟩ := frame zero_le_one h.full l
  obtain ⟨_,g,_,o,_,o₀,_,o₁⟩ := frame (le_of_lt hl) h.suffix l
  let α := r*(p.model.X r).v
  let β := r*(q.model.X r).v*(C r b+α*S r b)
  have left := a.add j α
  have right := (left.shift hb unit).add o β
  apply convertMean hr
  rw [z.bvTarget l]
  refine ⟨_,_,_,_,left.trim (b:=b) (by grind),right,?_,?_,?_,?_,?_⟩
  · rw [t,i]; grind
  · rw [Semiring.add_zero,o₀]; grind
  · rw [unit]
  · rw [k,m,show 0+α*1=r*(p.model.X r).v*1 by unfold α; grind]
    exact p.leaf l 1
  · rw [Semiring.add_zero,o₁,show u b+α*v b+β*1-(u b+α*v b)=β by grind]
    exact q.leaf l _

theorem solution (p : Solver d) (q : Solver e)
    (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (h : Path b c (kernel hc σ) (kernel hc (regSuffix σ hb unit)) C S A B)
    (z : Matches b c C S B P T V W) (hr : 0 ≤ r) :
    Mean w w₁ w₂ b c L₁ L₂ r (val (profile P T V W p.model.X q.model.X) r) := by
  by_cases u : r=0
  · subst r
    have i : (p.model.X 0).v=d.mass := p.atZero
    have j : (q.model.X 0).v=e.mass := q.atZero
    rw [z.regZero hc h,i,j]
    exact originMean hc σ d e hb hl unit
  exact positiveMean p q hc hb hl unit h z (by grind)

#print axioms solution

end Short.RI
