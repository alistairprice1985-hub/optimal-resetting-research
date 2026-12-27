import VolBV
import VolProfile
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {b c r : R} {w f g u v : R → R}
variable {C S A B : R → R → R} {P T V W : R → Jet R}
variable {s : BVSpeed 1 w}

theorem Matches.bvOrigin (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) (t : Pair (bvKernel hc s) C S) : (P 0).v=I (I w) 1 := by
  have q := t.cos
  have l := endpoint (zero_le_one (R:=R))
  have p := q.entire l
  obtain ⟨Z,h⟩ := p.offset.realize hc
  have e : (P 0).v=(Z 0).v := by
    apply agreeZero z.mean.diff h.curve.diff
    intro x hx
    have d := transferOffset p (q.represent hc q l) h.val (le_of_lt hx)
    rw [cosInit] at d
    have j := (z.identify x (le_of_lt hx)).1
    have a : x*(P x).v=x*(Z x).v := by grind
    exact le_antisymm (YLow.cancel hx (by grind)) (YLow.cancel hx (by grind))
  rw [e,h.val.zero p.offset]
  change I (I (wt w (mono 0))) 1=I (I w) 1
  have a : wt w (mono 0)=w := by
    funext x
    unfold wt mono
    rw [Semiring.pow_zero]
    grind
  rw [a]

theorem Matches.bvZero (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) {k : Kernel c} (p : Path b c (bvKernel hc s) k C S A B)
    (X Y : R → Jet R) :
    val (profile P T V W X Y) 0=I (I w) 1+(X 0).v+c*(Y 0).v := by
  have a := z.bvOrigin hc p.full
  have l : Inside 1 b := ⟨p.first,by have := p.length; have := p.last; grind⟩
  have d := p.full.cos.equation 0 (le_refl _) b l
  have f := p.full.sin.equation 0 (le_refl _) 1 (endpoint zero_le_one)
  have h := p.suffix.sin.equation 0 (le_refl _) c (endpoint (le_of_lt p.last))
  unfold mono at d f h
  rw [Semiring.pow_zero] at d
  rw [Semiring.pow_succ,Semiring.pow_zero] at f h
  obtain ⟨_,j,v,_⟩ := z.identify 0 (le_refl _)
  simp only [val,profile,YLow.mean,YLow.interval,junction,add,times,rate]
  rw [a,←j,v]
  grind

theorem Matches.bvTarget (z : Matches b c C S B P T V W)
    (hr : 0 ≤ r) (X Y : R → Jet R) :
    1+r*val (profile P T V W X Y) r=C r 1+r*(X r).v*S r 1+
      r*(Y r).v*(C r b+r*(X r).v*S r b)*B r c := by
  obtain ⟨a,j,v,u⟩ := z.identify r hr
  simp only [val,profile,YLow.mean,YLow.interval,junction,add,times,rate]
  rw [a,j,v,u]
  grind

theorem bvCriterion (hc : CompleteUnit R) (s : BVSpeed 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    {X Y : R → Jet R} (x : Response X) (y : Response Y)
    (low : 0 ≤ (X 0).v+12*(X 0).d) :
    ∃ C S A B P T V W, Path b c (bvKernel hc s) (bvKernel hc (bvSuffix s hb unit)) C S A B ∧
      Matches b c C S B P T V W ∧
      val (profile P T V W X Y) 0=I (I w) 1+(X 0).v+c*(Y 0).v ∧
      (∀ r, 0 ≤ r → 1+r*val (profile P T V W X Y) r=C r 1+r*(X r).v*S r 1+
        r*(Y r).v*(C r b+r*(X r).v*S r b)*B r c) ∧
      Unimodal (profile P T V W X Y) ∧ Unimodal (profile P T V W Y X) := by
  obtain ⟨C,S,A,B,P,T,V,W,p,z⟩ := bvPath hc s hb hl unit
  have t := z.factors
  refine ⟨C,S,A,B,P,T,V,W,p,z,z.bvZero hc p X Y,fun _ hr => z.bvTarget hr X Y,
    criterion hc z.mean t.s t.v t.w t.vpos x y low,?_⟩
  have e : profile P T V W Y X=profile P V T W X Y := funext (fun _ => swap _ _ _ _ _ _ _)
  rw [e]
  exact criterion hc z.mean t.v t.s t.w t.spos x y low

#print axioms bvCriterion
end Short.Vol
