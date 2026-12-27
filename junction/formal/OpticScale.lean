import OpticStretch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
variable {w f g : R → R} {K K' : R}
def physical (b : R) (w : R → R) := fun x => b^2*w (b*x)
theorem physicalSegment (p : Segment w L K) (i : 1≤b) (e : b*X=L)
    (u : b^2*K≤K') : Segment (physical b w) X K' := by
  have jp : 0<b := by grind
  have j := square jp
  have y := powWeak zero_le_one i 2
  have z (x : R) (h : Inside X x) : Inside L (b*x) :=
    ⟨mul_nonneg (le_of_lt jp) h.1,by rw [←e];exact mul_le_mul_of_nonneg_left h.2 (le_of_lt jp)⟩
  refine ⟨p.complete,?_,⟨(expandReg p.speed.variation jp e).scale (b^2),?_⟩,?_⟩
  · apply (mul_lt_mul_iff_of_pos_left jp).mp;rw [e,Semiring.mul_zero];exact p.len
  · intro x h
    have := mul_le_mul_of_nonneg_left (p.speed.floor _ (z _ h)) (le_of_lt j)
    unfold physical;grind
  intro x h
  exact le_trans (mul_le_mul_of_nonneg_left (p.upper _ (z _ h)) (le_of_lt j)) u
theorem physicalResponse {p : Segment w L K} {q : Segment (physical b w) X K'}
    (s : Solver p) (t : Solver q) (i : 0<b) (e : b*X=L) (h : 0≤r) :
    r*t.model.rho r=b*(r*s.model.rho r) := by
  obtain ⟨v,d,j,k,m⟩ := s.traces h
  obtain ⟨a,g,f⟩ := d.second
  have leaf : Leaf (physical b w) X r 0 1 (b*(r*s.model.rho r)) := by
    have hc := p.complete
    refine ⟨_,_,⟨hc,expandPr hc d.first i e,_,(expandPr hc g i e).scale hc b,?_⟩,?_,?_,?_⟩
    · intro x z
      have u : Inside L (b*x) := ⟨mul_nonneg (le_of_lt i) z.1,by
        rw [←e];exact mul_le_mul_of_nonneg_left z.2 (le_of_lt i)⟩
      rw [f _ u]
      unfold physical;grind
    · rw [Semiring.mul_zero];exact j
    · rw [Semiring.mul_zero,←m];grind
    rw [e,k];grind
  have := t.force h leaf
  grind
#print axioms physicalSegment
#print axioms physicalResponse
end Optical
