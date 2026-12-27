import TreeModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}

theorem noClock (hc : CompleteUnit R) (p : Regular w) (s e L : R) :
    Edge w L 0 1 (fun t => s+e*t+I (I w) t) (fun t => e+I w t) := by
  have d := (ftc hc p).2
  have t := (ftc hc (prim hc p)).2
  constructor
  · apply (((D.const s).add (scaled e D.id)).add t).eq
    intro x _
    unfold scale; grind
  refine ⟨_,(D.const e).add d,?_⟩
  intros; grind

theorem initial (hc : CompleteUnit R) (p : Regular w) : I (I w) 0=0 :=
  (ftc hc (prim hc p)).1

theorem leafZero (d : Segment w L K) (s : R) : Leaf w L 0 1 s d.mass := by
  have h := noClock d.complete d.speed.regular s (-d.mass) L
  refine ⟨_,_,h,?_,?_,?_⟩
  · rw [initial d.complete d.speed.regular]; grind
  · rw [(ftc d.complete d.speed.regular).1]; grind
  · unfold Segment.mass
    grind

theorem Edge.linear (p : Edge w L 0 1 f g) (a : R) :
    Edge w L 0 1 (fun t => f t+a*t) (fun t => g t+a) := by
  obtain ⟨z,q,l⟩ := p.second
  constructor
  · apply (p.first.add (scaled a D.id)).eq
    intro t _
    unfold scale; grind
  refine ⟨_,q.add (D.const a),?_⟩
  intro t h
  rw [l _ h]; grind

theorem originMean (hc : CompleteUnit R) (speed : Speed 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    Mean w w₁ w₂ b c L₁ L₂ 0 (I (I w) 1+d.mass+c*e.mass) := by
  have p := noClock hc speed.regular 0 d.mass 1
  have q := (p.shift hb unit).linear e.mass
  refine ⟨_,_,_,_,p.trim (b:=b) (by grind),q,?_,?_,?_,?_,?_⟩
  · rw [initial hc speed.regular]; grind
  · rw [show b+0=b by grind]; grind
  · rw [unit]; grind
  · rw [(ftc hc speed.regular).1,show d.mass+0=d.mass by grind]
    exact leafZero d 0
  · rw [show b+0=b by grind,show d.mass+I w b+e.mass-(d.mass+I w b)=e.mass by grind]
    exact leafZero e _

#print axioms originMean
end Short.Phys
