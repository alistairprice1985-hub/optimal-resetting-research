import AngleKernel
import VolBVProfile
import RegPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open Short.Taylor Short.Angle
variable {q : R}
variable {C S A B : R → R → R} {P T V W : R → Jet R}
variable {σ : Density 1 w}

theorem fixedCertificate (hc : CompleteUnit R) (s : Density 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) : Certificate w b c (b^2+c^2) := by
  have bb : Inside 1 b := ⟨hb,by grind⟩
  have a : (1:R)^3 ≤ 6*cost w 1 := s1 (RI.kernel hc s) 1 (endpoint zero_le_one)
  have d : b^2 ≤ 2*base w b := c1 (RI.kernel hc s) b bb
  have e : b^3 ≤ 6*cost w b := s1 (RI.kernel hc s) b bb
  have f : c^3 ≤ 6*right w b c :=
    s1 (RI.kernel hc (regSuffix s hb unit)) c (endpoint (le_of_lt hl))
  rw [Semiring.one_pow] at a
  have bc := mul_nonneg hb (le_of_lt hl)
  have l := congrArg (fun t => t^2) unit
  dsimp only at l
  rw [Semiring.one_pow] at l
  have := mul_le_mul_of_nonneg_right d (le_of_lt hl)
  have := mul_le_mul_of_nonneg_right e (le_of_lt hl)
  have := mul_le_mul_of_nonneg_left f hb
  have := mul_nonneg (sq_nonneg (a:=b)) (le_of_lt hl)
  constructor
  · have x := mul_le_mul_of_nonneg_right bb.2 hb
    have y := mul_le_mul_of_nonneg_right (show c ≤ 1 by grind) (le_of_lt hl)
    grind
  · grind
  unfold weight
  grind


theorem slopes (hc : CompleteUnit R) {ν : Density c (fun x => w (b+x))}
    (p : Path b c (RI.kernel hc σ) (RI.kernel hc ν) C S A B)
    (z : Matches b c C S B P T V W) (ha : 0 < a) (eq : a*q=6) (l : Certificate w b c a) :
    Supports q T ∧ Supports q V ∧ Supports q W := by
  have h := initial hc p z
  obtain ⟨i,j,k,m,n,u⟩ := h
  refine ⟨support ha eq ?_,support ha eq ?_,support ha eq ?_⟩
  · rw [i,j,Semiring.mul_one]; exact l.full
  · rw [k,m]; exact l.vertical
  rw [n,u,←Semiring.mul_assoc]; exact l.cross


theorem _root_.Short.Vol.Matches.regOrigin (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) (t : Pair (RI.kernel hc σ) C S) : (P 0).v=I (I w) 1 := by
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

theorem _root_.Short.Vol.Matches.regZero (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) {k : Kernel c} (p : Path b c (RI.kernel hc σ) k C S A B)
    (X Y : R → Jet R) :
    val (profile P T V W X Y) 0=I (I w) 1+(X 0).v+c*(Y 0).v := by
  have a := z.regOrigin hc p.full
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


#print axioms fixedCertificate
#print axioms slopes
#print axioms Short.Vol.Matches.regZero

end Short.RI
