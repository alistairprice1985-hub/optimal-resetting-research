import VolKernel
import VolLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {L x b c r : R} {k : Kernel L} {U V : R → R → R}

structure Pair (k : Kernel L) (C S : R → R → R) : Prop where
  cos : Solves k.op (mono 0) C
  sin : Solves k.op (mono 1) S

theorem cosInit (k : Kernel L) (x : R) :
    coeff k.op (mono 0) x 0=1 := by
  unfold coeff; rw [iter]; unfold mono; rw [Semiring.pow_zero]

theorem sinInit (k : Kernel L) (x : R) :
    coeff k.op (mono 1) x 0=x := by
  unfold coeff; rw [iter]; unfold mono
  rw [Semiring.pow_succ,Semiring.pow_zero]; grind

theorem Pair.cosLeg (h : Pair k U V) (hx : Inside L x) :
    Leg x 1 (coeff k.op (mono 0) x) := by
  refine ⟨h.cos.entire hx,cosInit k x,?_⟩
  rw [cosInit]
  have e := c1 k x hx
  have p := (h.cos.entire hx).nn 1
  change x^2 ≤ 2*iter k.op (mono 0) 1 x at e
  unfold coeff at *
  grind

theorem Pair.sinLeg (h : Pair k U V) (hx : Inside L x) :
    Leg x x (coeff k.op (mono 1) x) := by
  refine ⟨h.sin.entire hx,sinInit k x,?_⟩
  rw [sinInit]
  have e := s1 k x hx
  change x^3 ≤ 6*iter k.op (mono 1) 1 x at e
  unfold coeff
  grind

theorem whole (hc : CompleteUnit R) {k : Kernel (1:R)} (h : Pair k U V) :
    ∃ P S, PathMean P ∧ PathFactor S ∧
      (∀ r, 0 ≤ r → 0 < (S r).v) ∧
      (∀ r, 0 ≤ r → U r 1=1+r*(P r).v ∧ V r 1=(S r).v) := by
  have l := endpoint (zero_le_one (R:=R))
  have p := h.cos.entire l
  have z : 1 ≤ 24*coeff k.op (mono 0) 1 2 := by
    have := c2 k 1 l
    unfold scale mono at this
    rw [Semiring.one_pow] at this
    exact this
  have t : 0 < coeff k.op (mono 0) 1 3 := by
    have := c3 k 1 l
    change (1:R)^6 ≤ 720*iter k.op (mono 0) 3 1 at this
    rw [Semiring.one_pow] at this
    unfold coeff
    grind
  obtain ⟨P,m,e⟩ := pathMean hc p.offset z t
  have one : coeff k.op (mono 1) 1 0=1 := sinInit _ _
  have j := h.sinLeg l
  have s : coeff k.op (mono 1) 1 0 ≤ 12*coeff k.op (mono 1) 1 1 := by
    have := j.slope
    have := j.nn 1
    grind
  obtain ⟨S,q,w⟩ := pathFactor hc j.toEntire s
  refine ⟨P,S,m,q,?_,?_⟩
  · intro r hr
    have a := (w.signs r hr).1
    rw [one] at a
    exact lt_of_lt_of_le zero_lt_one a
  intro r hr
  have b := transferOffset p (h.cos.represent hc h.cos l) e.val hr
  rw [cosInit] at b
  exact ⟨b,(identify hc h.sin h.cos l w hr).symm⟩

/-- The full pair supplies the transfer up to b as well as up to 1.
The second pair supplies the suffix transfer in its own coordinate. -/
structure Path (b c : R) (k : Kernel (1:R)) (t : Kernel c)
    (C S A B : R → R → R) : Prop where
  first : 0 ≤ b
  last : 0 < c
  length : b+c=1
  full : Pair k C S
  suffix : Pair t A B
  same : ∀ x, Inside c x → t.w x=k.w (b+x)

structure Matches (b c : R) (C S B : R → R → R) (P T V W : R → Jet R) : Prop where
  mean : PathMean P
  factors : Factors T V W
  identify : ∀ r, 0 ≤ r → C r 1=1+r*(P r).v ∧ S r 1=(T r).v ∧
    (V r).v=C r b*B r c ∧ (W r).v=S r b*B r c

theorem path (hc : CompleteUnit R) {k : Kernel (1:R)} {t : Kernel c}
    {C S A B : R → R → R} (p : Path b c k t C S A B) :
    ∃ P T V W, Matches b c C S B P T V W := by
  have hb : Inside 1 b := ⟨p.first,by have := p.length; have := p.last; grind⟩
  have hc' := endpoint (le_of_lt p.last)
  have cb := p.full.cosLeg hb
  have sb := p.full.sinLeg hb
  have sc := p.suffix.sinLeg hc'
  obtain ⟨P,T,m,q,ps,eq⟩ := whole hc p.full
  obtain ⟨X,u⟩ := cb.toEntire.realize hc
  obtain ⟨Y,v⟩ := sb.toEntire.realize hc
  obtain ⟨Z,w⟩ := sc.toEntire.realize hc
  have j := Taylor.multiply p.length u w cb.slope sc.slope
  have h := Taylor.multiply p.length v w sb.slope sc.slope
  refine ⟨P,T,Taylor.mul X Z,Taylor.mul Y Z,m,⟨q,j,h,ps,?_⟩,?_⟩
  · intro r hr
    have l := (u.signs r hr).1
    have d := (w.signs r hr).1
    rw [cb.base] at l
    rw [sc.base] at d
    exact mul_pos (lt_of_lt_of_le zero_lt_one l) (lt_of_lt_of_le p.last d)
  intro r hr
  refine ⟨(eq r hr).1,(eq r hr).2,?_⟩
  simp only [Taylor.mul,times]
  rw [identify hc p.full.cos p.full.cos hb u hr,
    identify hc p.full.sin p.full.cos hb v hr,
    identify hc p.suffix.sin p.suffix.cos hc' w hr]
  exact ⟨rfl,rfl⟩

#print axioms path
end Short.Vol
