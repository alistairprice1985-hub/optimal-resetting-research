import RegCutoff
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
theorem secant (p : D f g) (hc : CompleteUnit R) (i : 0≤a) (j : a<b) :
    ∃ x, a<x ∧ x<b ∧ (b-a)*g x=f b-f a := by
  have s := ((D.const (b-a)).mul (p.sub (D.const (f a)))).sub
    ((D.const (f b-f a)).mul (D.id.sub (D.const a)))
  obtain ⟨x,l,r,q⟩ := s.rolle hc i j (by grind)
  try dsimp only at q
  exact ⟨x,l,r,by grind⟩

theorem nondecreasing (p : D f g) (hc : CompleteUnit R) (i : 0≤a) (j : a<b)
    (h : ∀ x,0≤x → 0≤g x) : f a≤f b := by
  obtain ⟨x,l,_,e⟩ := secant p hc i j
  have := mul_nonneg (show 0≤b-a by grind) (h x (by grind))
  grind

theorem crest (p : D f g) (hc : CompleteUnit R) (i : 0≤a) (j : a<b) (k : b<c)
    (nn : ∀ t,0≤t → 0≤h t)
    (rise : ∀ x y,0≤x → x<y → h x*g x < h y*g y) :
    f b≤f a ∨ f b≤f c := by
  obtain ⟨x,l,r,e⟩ := secant p hc i j
  obtain ⟨y,u,v,d⟩ := secant p hc (by grind) k
  by_cases w : g x≤0
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0≤b-a by grind) w
    exact Or.inl (by grind)
  have s := mul_nonneg (nn x (by grind)) (show 0≤g x by grind)
  have t := rise x y (by grind) (by grind)
  have w' : 0≤g y := by
    apply Classical.byContradiction
    intro H
    have := mul_nonpos_of_nonneg_of_nonpos (nn y (by grind)) (show g y≤0 by grind)
    grind
  have := mul_nonneg (show 0≤c-b by grind) w'
  exact Or.inr (by grind)

def frozen (x : R) := fun _ : R=>Jet.mk x 0 0

theorem cold (p : 0≤x) : Response (frozen x) := by
  refine ⟨⟨D.const x,D.const 0⟩,?_⟩
  intro r _
  constructor <;> simp only [frozen] <;> grind
theorem noPeak (hc : CompleteUnit R)
    (p : PathMean P) (s : PathFactor S) (v : PathFactor V)
    (w : PathFactor W) (pv : ∀ r, 0 ≤ r → 0 < (V r).v)
    (x : Response X) (y : Response Y)
    (low : 0 ≤ (X 0).v+12*(X 0).d) (i : 0≤a) (j : a<b) (k : b<c) :
    val (profile P S V W X Y) b≤val (profile P S V W X Y) a ∨
    val (profile P S V W X Y) b≤val (profile P S V W X Y) c := by
  let B := strand V W X
  let M := profile P S V W X Y
  have db : Curve B := v.toCurve.strand w.toCurve x.toCurve
  have dm : Curve M := p.toCurve.mean s.toCurve v.toCurve w.toCurve x.toCurve y.toCurve
  have hs := fun r hr => shapeAll (r:=r) hc s.toCurve s.atZero s.signs hr
  have hv := fun r hr => shapeAll (r:=r) hc v.toCurve v.atZero v.signs hr
  have hw := fun r hr => shapeAll (r:=r) hc w.toCurve w.atZero w.signs hr
  have hx := fun r hr => shortAll (r:=r) hc x.toCurve low x.tail hr
  have bp (r : R) (hr : 0 ≤ r) : 0 < (B r).v :=
    junctionPos hr (pv r hr) (hw r hr) (hx r hr)
  have good (r : R) (hr : 0 ≤ r) : 0 < twist (B r) (M r) :=
    twistMean hr (p.pos r hr).1 (p.pos r hr).2 (hs r hr) (hv r hr) (hw r hr)
      (pv r hr) (hx r hr) (y.tail r hr)
  have rise (a b : R) (lo : 0 ≤ a) (ab : a < b) : sq B a*grad M a < sq B b*grad M b := by
    apply (gain db dm).strict hc lo ab
    intro t l _
    have nn := le_trans lo (le_of_lt l)
    exact mul_pos (bp t nn) (good t nn)
  exact crest dm.diff hc i j k (fun t l=>le_of_lt (mul_pos (bp t l) (bp t l))) rise
end BarrierCap
