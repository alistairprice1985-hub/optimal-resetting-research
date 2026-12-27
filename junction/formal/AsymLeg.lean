import AsymWitness
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Short.Vol Short.Taylor
variable {x r Y : R} {a : Nat → R} {F : R → R} {C S : R → R → R}

structure Leg (Y : R) (a : Nat → R) (F : R → R) (s : Series R) : Prop where
  good : s.Good Y
  v : ∀ y, s.v y=a 0
  d : ∀ y, s.d y=a 1
  sec : ∀ y, s.sec y 0=a 2
  atR : ∀ y r, 0 ≤ r → F r=s.atR y r
  lo : ∀ y r, 0 ≤ r → s.v y+r*s.d y ≤ s.atR y r
  pos : ∀ y, 0 ≤ s.d y

theorem leg (hc : CompleteUnit R) (Y : R) (ha : Entire a) (hf : Represents a F) :
    ∃ s : Series R, Leg Y a F s := by
  obtain ⟨g,u,v,h⟩ := Band.tail3 hc Y ha hf
  refine ⟨⟨fun _ => a 0,fun _ => a 1,fun _ r => a 2+r*g r⟩,
    ⟨Cont.const _,Cont.const _,(Cont.const _).add (Cont.rate.mul u)⟩,fun _ => rfl,fun _ => rfl,
    fun _ => ?_,fun _ => h,?_,fun _ => ha.nn _⟩
  · dsimp; grind
  intro y r hr
  have := ha.nn 2
  have := mul_nonneg hr (v r hr)
  have := mul_nonneg hr (mul_nonneg hr (show 0 ≤ a 2+r*g r by grind))
  simp only [Series.atR,Series.gap]; grind

structure Piece (Y x : R) (F : R → R) (s : Series R) (l k : R) : Prop where
  good : s.Good Y
  v : ∀ y, s.v y=x
  d : ∀ y, s.d y=l
  sec : ∀ y, s.sec y 0=k
  atR : ∀ y r, 0 ≤ r → F r=s.atR y r
  lo : ∀ y r, 0 ≤ r → x+r*l ≤ s.atR y r
  pos : 0 ≤ l

theorem Leg.piece {s : Series R} (h : Leg Y a F s) (e : a 0=x) :
    Piece Y x F s (a 1) (a 2) := by
  subst x
  refine ⟨h.good,h.v,h.d,h.sec,h.atR,?_,?_⟩
  · intro y r hr
    simpa only [h.v,h.d] using h.lo y r hr
  simpa only [h.d] using h.pos 0

theorem sine (hc : CompleteUnit R) (Y : R) (k : Pair (Band.unitK hc) C S)
    (hx : Short.Vol.Inside 1 x) :
    ∃ s l u, Piece Y x (fun r => S r x) s l u ∧ 6*l=x^3 := by
  obtain ⟨s,h⟩ := leg hc Y (k.sin.entire hx) (k.sin.represent hc k.cos hx)
  refine ⟨s,_,_,h.piece (sinInit _ _),?_⟩
  have v := Band.step hc (Band.start hc 1) x hx
  simp only [Semiring.natCast_succ,Semiring.natCast_zero,mono,Nat.reduceAdd] at v
  unfold coeff
  grind

theorem cosine (hc : CompleteUnit R) (Y : R) (k : Pair (Band.unitK hc) C S)
    (hx : Short.Vol.Inside 1 x) :
    ∃ s l u, Piece Y 1 (fun r => C r x) s l u ∧ 2*l=x^2 := by
  obtain ⟨s,h⟩ := leg hc Y (k.cos.entire hx) (k.cos.represent hc k.cos hx)
  refine ⟨s,_,_,h.piece (cosInit _ _),?_⟩
  have v := Band.step hc (Band.start hc 0) x hx
  simp only [Semiring.natCast_succ,Semiring.natCast_zero,mono,Nat.reduceAdd] at v
  unfold coeff
  grind
#print axioms sine
end Asym
