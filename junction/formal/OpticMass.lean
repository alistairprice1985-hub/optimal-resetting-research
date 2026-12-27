import OpticScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
variable {w : R → R} {K K' : R} {js : List (Tile R)}
theorem physicalMass (p : Segment w L K) (q : Segment (physical b w) X K') (i : 0<b)
    (e : b*X=L) : q.mass=b*p.mass := by
  have hc := p.complete
  have s := (expandPr hc (Pr.primitive p.speed.variation hc) i e).scale hc b
  have j := s.delta (Pr.primitive q.speed.variation hc) hc (le_refl _) (le_of_lt q.len)
    (le_refl _) (by intro z _ _;unfold physical;grind)
  rw [e,Semiring.mul_zero,p.speed.variation.zero hc (le_of_lt p.len),
    q.speed.variation.zero hc (le_of_lt q.len)] at j
  unfold Segment.mass;grind

theorem Fitted.last (p : Fitted B L js w) (i : 0<x) (j : x<L) :
    w (width js+x)=B*1024 := by
  induction js generalizing w with
  | nil => rw [Fitted] at p;rw [width,show (0:R)+x=x by grind];exact p x i j
  | cons J js ih =>
    rw [Fitted] at p
    rw [width,Semiring.add_assoc]
    exact ih p.2.2

theorem Installed.mass (o : Installed p n d y t k B X K js) :
    1024*B≤o.arm.mass := by
  have hc := o.arm.complete
  have h := o.arm.speed.variation
  have q := Pr.primitive h hc
  have i := o.fitted.length
  have j := o.space
  have w := rise hc q (le_refl _) i (show width js≤X by grind)
    (fun z a b => o.arm.nn z ⟨a,by grind⟩)
  rw [h.zero hc (le_of_lt o.arm.len)] at w
  have y := q.delta (Pr.affine hc X 0 (B*1024)) hc i (by grind : width js≤X)
    (le_refl _) (by
      intro z a b
      have := o.fitted.last (x:=z-width js) (by grind) (by grind)
      rw [show width js+(z-width js)=z by grind] at this
      exact this)
  have e := o.tail.speed.floor 0 ⟨le_refl _,le_of_lt o.tail.len⟩
  have := mul_le_mul_of_nonneg_right j (show 0≤B by grind)
  unfold Segment.mass
  grind
#print axioms physicalMass
#print axioms Installed.mass
end Optical
