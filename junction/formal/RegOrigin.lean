import RegLeaf
import RegBasis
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

theorem noClock (hc : CompleteUnit R) (p : Reg L w) (s e : R) :
    Edge w L 0 1 (fun t => s+e*t+I (I w) t) (fun t => e+I w t) := by
  have d := Pr.primitive p hc
  have t := Pr.primitive (d.reg hc) hc
  refine ⟨hc,(Pr.affine hc L s e).plus t hc,_,(Pr.const hc e).plus d hc,?_⟩
  intros; grind

theorem initial (hc : CompleteUnit R) (p : Reg L w) (hl : 0 ≤ L) :
    I (I w) 0=0 := (ofBV (p.map hc)).zero hc hl

theorem leafZero (d : Segment w L K) (s : R) : Leaf w L 0 1 s d.mass := by
  have h := noClock d.complete d.speed.variation s (-d.mass)
  refine ⟨_,_,h,?_,?_,?_⟩
  · rw [initial d.complete d.speed.variation (le_of_lt d.len)]; grind
  · rw [d.speed.variation.zero d.complete (le_of_lt d.len)]; grind
  · unfold Segment.mass
    grind


theorem Edge.linear (p : Edge w L 0 1 f g) (a : R) :
    Edge w L 0 1 (fun t => f t+a*t) (fun t => g t+a) := by
  obtain ⟨z,q,l⟩ := p.second
  have hc := p.complete
  refine ⟨hc,(p.first.plus (Pr.affine hc L 0 a) hc).change (by intros; grind),
    _,q.plus (Pr.const hc a) hc,?_⟩
  intro t h
  rw [l _ h]; grind

theorem originMean (hc : CompleteUnit R) (speed : Density 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    Mean w w₁ w₂ b c L₁ L₂ 0 (I (I w) 1+d.mass+c*e.mass) := by
  have p := noClock hc speed.variation 0 d.mass
  have q := (p.shift hb unit).linear e.mass
  refine ⟨_,_,_,_,p.trim (b:=b) (by grind),q,?_,?_,?_,?_,?_⟩
  · rw [initial hc speed.variation zero_le_one]; grind
  · rw [show b+0=b by grind]; grind
  · rw [unit]; grind
  · rw [speed.variation.zero hc zero_le_one,show d.mass+0=d.mass by grind]
    exact leafZero d 0
  · rw [show b+0=b by grind,show d.mass+I w b+e.mass-(d.mass+I w b)=e.mass by grind]
    exact leafZero e _

#print axioms originMean


theorem Density.restrict (p : Density L w) (h : b ≤ L) : Density b w :=
  ⟨p.variation.restrict h,fun x hx => p.floor x ⟨hx.1,le_trans hx.2 h⟩⟩

theorem kills (_hc : CompleteUnit R) (speed : Density 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (z : Tree w w₁ w₂ b c L₁ L₂ r 0 0 t) : t=0 := by
  obtain ⟨f,g,u,v,i,j,a,k,o,p,q⟩ := z
  have l := i.vanish (speed.restrict (show b ≤ 1 by grind)) hr a
    (Solver.noFlux d hr p) (endpoint hb)
  rw [l.1] at k q
  have v0 : v 0=0 := by
    have := Solver.noFlux e hr q
    obtain ⟨_,_⟩ := l
    grind
  exact o.symm.trans (j.vanish (regSuffix speed hb unit) hr k v0 (endpoint (le_of_lt hl))).1

theorem only (hc : CompleteUnit R) (speed : Density 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (p : Mean w w₁ w₂ b c L₁ L₂ r x) (q : Mean w w₁ w₂ b c L₁ L₂ r y) : x=y := by
  have z := Tree.sub p q
  rw [show (0:R)-0=0 by grind] at z
  have := kills hc speed d e hb hl unit hr z
  grind

#print axioms solverExists
#print axioms only


end Short.RI
