import BarrierCapArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
theorem pathRise (hc : CompleteUnit R) (s : PathFactor S) (l : 0≤x) (j : x<y) :
    (S x).v≤(S y).v :=
  nondecreasing s.diff hc l j (fun _ hr => (s.signs _ hr).2.1)

theorem rising (hc : CompleteUnit R) (p : PathMean P) (f : Taylor.Factors S V W)
    (a : Bound X A) (b : Bound Y B) (l : 0≤x) (j : x<y) :
    x*val (profile P S V W X Y) x≤y*val (profile P S V W X Y) y := by
  have pn : 0≤(P x).v := by have := p.growing x l;grind
  have pa := nondecreasing p.diff hc l j (fun _ hr=>(p.pos _ hr).1)
  have lx := mul_nonneg l (a.response.tail _ l).nn
  have ly := mul_nonneg l (b.response.tail _ l).nn
  have ax := a.grow _ _ l j
  have by' := b.grow _ _ l j
  have h₀ := YLow.product l pn (le_of_lt j) pa
  have h₁ := YLow.product (f.s.signs _ l).1 lx (pathRise hc f.s l j) ax
  have h₂ := YLow.product (f.v.signs _ l).1 ly (pathRise hc f.v l j) by'
  have h₃ := YLow.product (f.w.signs _ l).1 (mul_nonneg lx ly) (pathRise hc f.w l j)
    (YLow.product lx ly ax by')
  simp only [val,profile,mean,add,YLow.interval,times,junction,rate]
  grind

structure Data (f : R → R) (A B : R) : Prop where
  path : ∃ P S V W X Y, PathMean P ∧ Taylor.Factors S V W ∧
    Bound X A ∧ Bound Y B ∧ ∀ r,0<r → f r=val (profile P S V W X Y) r

theorem data (hc : CompleteUnit R) (d₀ : Segment w₁ d K) (e₀ : Segment w₂ e K)
    (sp : Density 1 w₀) (hb : 0≤b) (hl : 0<c) (u : b+c=1)
    (h : ∀ r,0<r → Mean w₀ w₁ w₂ b c d e r (f r)) : Data f (K*d^2) (K*e^2) := by
  obtain ⟨C,S,A,B,P,T,V,W,l,j⟩ := regPath hc sp hb hl u
  obtain ⟨x⟩ := solverExists d₀
  obtain ⟨y⟩ := solverExists e₀
  refine ⟨P,T,V,W,x.model.X,y.model.X,j.mean,j.factors,solverCap x,solverCap y,?_⟩
  intro r hr
  exact only hc sp d₀ e₀ hb hl u (le_of_lt hr) (h r hr)
    (RI.solution x y hc hb hl u l j (le_of_lt hr))
end BarrierCap
