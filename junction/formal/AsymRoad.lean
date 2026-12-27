import AsymLeg
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Short.Vol
variable {b c l k i j u v Y r : R} {C S : R → R → R} {p q t : Series R}
structure Road (w : Point R) (Y : R) where
  base : Cr.Path R Y
  T : Series R
  W : Series R
  tg : T.Good Y
  wg : W.Good Y
  tl : ∀ y r, 0 ≤ r → w.c ≤ T.atR y r
  wl : ∀ y r, 0 ≤ r → w.c*w.b*(1+r*w.A) ≤ W.atR y r
  t0 : ∀ y, T.v y=w.c ∧ T.d y=w.c*w.J ∧ T.sec y 0=w.c*w.D
  w0 : ∀ y, W.v y=w.c*w.b ∧ W.d y=w.c*w.b*w.A

structure Match (C S : R → R → R) (a : Road w Y) : Prop extends Band.Fit C S a.base where
  branch : ∀ y r, 0 ≤ r → C r w.b*S r w.c=a.T.atR y r
  cross : ∀ y r, 0 ≤ r → S r w.b*S r w.c=a.W.atR y r

theorem quot (a : R) (hc : 0 < c) : c*(a/c) = a := by
  have u := Field.mul_inv_cancel (a:=c) (by grind)
  rw [Field.div_eq_mul_inv]
  rw [show c*(a*c⁻¹)=a*(c*c⁻¹) by grind,u,Semiring.mul_one]

theorem geometry (hb : 0 < b) (hc : 0 < c) (h : b+c=1) (d : 0 < i) (e : 0 ≤ j) (v : R) :
    ∃ w : Point R, w.b=b ∧ w.c=c ∧ w.c*w.J=i*c+j ∧ w.c*w.D=v := by
  have ha := quot (b^2+c^2) (show (0:R)<6 by grind)
  have cap := quot (1:R) (show (0:R)<6 by grind)
  have := mul_pos hb hc
  have := mul_pos hb hb
  have := mul_pos hc hc
  have sum : b^2+c^2+2*(b*c)=1 := by rw [show b^2+c^2+2*(b*c)=(b+c)^2 by grind,h,Semiring.one_pow]
  have pi := mul_pos d hc
  have pj := quot (i*c+j) hc
  exact ⟨⟨b,c,(b^2+c^2)/6,(i*c+j)/c,v/c,hb,hc,
    (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp (by grind),
    (mul_lt_mul_iff_of_pos_left hc).mp (by grind),
    (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp (by rw [ha,cap]; grind),h,ha⟩,
    rfl,rfl,pj,quot _ hc⟩

theorem productLo {x y u v : R} (a : 0 < b) (d : 0 < c)
    (s : 0 ≤ x) (t : 0 ≤ y) (h : 0 ≤ r)
    (f : b+r*x ≤ u) (g : c+r*y ≤ v) :
    b*c+r*(x*c+b*y) ≤ u*v := by
  have := mul_nonneg h s
  have := mul_nonneg h t
  have := mul_nonneg (mul_nonneg h s) (mul_nonneg h t)
  have := mul_le_mul_of_nonneg_right f (show 0 ≤ c+r*y by grind)
  have := mul_le_mul_of_nonneg_left g (show 0 ≤ u by grind)
  grind

theorem road (hc : CompleteUnit R) (k : Pair (Band.unitK hc) C S)
    (hb : 0 < b) (hl : 0 < c) (h : b+c=1) (Y : R) :
    ∃ w : Point R, w.b=b ∧ w.c=c ∧ ∃ a : Road w Y, Match C S a := by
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
  refine ⟨w,wb,wc,⟨a,p.mul q,t.mul q,pp.good.mul pq.good,pt.good.mul pq.good,?_,?_,?_,?_⟩,
    g,?_,?_⟩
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
  intro y r hr
  simp only [wb,wc,Series.at_mul,pt.atR y r hr,pq.atR y r hr]

#print axioms road
end Asym
