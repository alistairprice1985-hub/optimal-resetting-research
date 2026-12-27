import AsymSharp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Short.Vol
variable {b c l k i j u v Y r : R} {C S : R → R → R} {p q t : Series R}
theorem road (hc : CompleteUnit R) (k : Pair (Band.unitK hc) C S)
    (hb : 0 < b) (hl : 0 < c) (h : b+c=1) (Y : R) :
    ∃ w : Point R, w.b=b ∧ w.c=c ∧ 6*w.J = 3*b^2+c^2 ∧ ∃ a : Road w Y, Match C S a ∧
       ∀ y r, 0 ≤ r → w.c+r*(w.c*w.J) ≤ a.T.atR y r := by
  obtain ⟨a,g⟩ := Band.path hc Y k
  obtain ⟨p,i,u,pp,pi⟩ := cosine hc Y k (show Short.Vol.Inside 1 b from ⟨by grind,by grind⟩)
  obtain ⟨q,j,v,pq,pj⟩ := sine hc Y k (show Short.Vol.Inside 1 c from ⟨by grind,by grind⟩)
  obtain ⟨t,l,f,pt,pl⟩ := sine hc Y k (show Short.Vol.Inside 1 b from ⟨by grind,by grind⟩)
  have hi : 0 < i := by have := mul_pos hb hb; grind
  obtain ⟨w,wb,wc,wj,wd⟩ := geometry hb hl h hi pq.pos (u*c+i*j+v)
  have d : l*c+b*j = w.c*w.b*w.A := by
    have e := w.angle
    rw [wb,wc] at e ⊢
    have := congrArg (· * (c*b)) e
    have := congrArg (· * c) pl
    have := congrArg (· * b) pj
    grind
  have j6 : 6*w.J=3*b^2+c^2 := by
    rw [wc] at wj
    have := congrArg (· * c) pi
    have := congrArg (· * 6) wj
    apply le_antisymm
    all_goals apply (mul_le_mul_iff_of_pos_left hl).mp
    all_goals grind
  refine ⟨w,wb,wc,j6,⟨a,p.mul q,t.mul q,pp.good.mul pq.good,pt.good.mul pq.good,?_,?_,?_,?_⟩,
    ⟨g,?_,?_⟩,?_⟩
  · intro y r hr
    rw [wc,Series.at_mul]
    have := productLo zero_lt_one hl pp.pos pq.pos hr (pp.lo y r hr) (pq.lo y r hr)
    have := mul_nonneg hr (mul_nonneg pp.pos (le_of_lt hl))
    have := mul_nonneg hr pq.pos
    grind
  · intro y r hr
    rw [Series.at_mul]
    have e := productLo hb hl pt.pos pq.pos hr (pt.lo y r hr) (pq.lo y r hr)
    rw [d] at e
    rw [wc,wb] at e ⊢
    grind
  · intro y
    simp only [Series.mul,Series.at_zero,pp.v,pq.v,pp.d,pq.d,pp.sec,pq.sec,wc]
    grind
  · intro y
    simp only [Series.mul,pt.v,pq.v,pt.d,pq.d]
    grind
  · intro y r hr
    simp only [wb,wc,Series.at_mul,pp.atR y r hr,pq.atR y r hr]
  · intro y r hr
    simp only [wb,wc,Series.at_mul,pt.atR y r hr,pq.atR y r hr]
  intro y r hr
  change w.c+r*(w.c*w.J) ≤ (p.mul q).atR y r
  rw [wj,wc]
  change c+r*(i*c+j) ≤ (p.mul q).atR y r
  rw [Series.at_mul]
  have := productLo zero_lt_one hl pp.pos pq.pos hr (pp.lo y r hr) (pq.lo y r hr)
  grind

#print axioms road
end Asym.Rev
