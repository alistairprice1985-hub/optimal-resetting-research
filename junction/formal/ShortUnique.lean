import ShortCurve
import ShortExtreme
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} 

variable {P S V W X Y : R → Jet R}

/-- Convex path factors with their normalized first Taylor coefficients.
The optional factor W can vanish identically. -/
structure PathFactor (A : R → Jet R) : Prop extends Curve A where
  atZero : (A 0).v ≤ 12*(A 0).d
  signs : ∀ r, 0 ≤ r → 0 ≤ (A r).v ∧ 0 ≤ (A r).d ∧ 0 ≤ (A r).dd

structure PathMean (P : R → Jet R) : Prop extends Curve P where
  growing : ∀ r, 0 ≤ r → r ≤ 24*(P r).v
  pos : ∀ r, 0 ≤ r → 0 ≤ (P r).d ∧ 0 < (P r).dd

structure Response (X : R → Jet R) : Prop extends Curve X where
  tail : ∀ r, 0 ≤ r → Tail (X r)

/-- Both the local-minimum set and the global-minimum set are singletons.
The nonnegative derivative-zero set has at most one point. -/
def Unimodal (F : R → Jet R) : Prop :=
  UniqueWell (val F) ∧
  (∀ a b, 0 ≤ a → 0 ≤ b → (F a).d=0 → (F b).d=0 → a=b) ∧
  ∀ a, 0 ≤ a → (F a).d=0 → 0 < (F a).dd

theorem criterion (hc : CompleteUnit R)
    (p : PathMean P) (s : PathFactor S) (v : PathFactor V)
    (w : PathFactor W) (pv : ∀ r, 0 ≤ r → 0 < (V r).v)
    (x : Response X) (y : Response Y)
    (low : 0 ≤ (X 0).v+12*(X 0).d) : Unimodal (profile P S V W X Y) := by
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
  have high (r : R) (hr : 0 ≤ r) : r ≤ 24*val M r :=
    profileLower (p.growing r hr) (hs r hr) (hv r hr) (hw r hr) (hx r hr) (y.tail r hr) hr
  have pos2 (r : R) (hr : 0 ≤ r) : 0 ≤ sq B r := le_of_lt (mul_pos (bp r hr) (bp r hr))
  exact ⟨unique dm.diff hc high pos2 rise,fun a b => oneZero (a:=a) (b:=b) rise,
    fun a l => positiveAtZeroDerivative (bp a l) (good a l)⟩

/-- Uniform 2/9 criterion. The only geometric input specific to the short
segment is the upper bound on its integrated squared tail at rate zero. -/
theorem threshold (hc : CompleteUnit R)
    (p : PathMean P) (s : PathFactor S) (v : PathFactor V)
    (w : PathFactor W) (pv : ∀ r, 0 ≤ r → 0 < (V r).v)
    (x : Response X) (y : Response Y) (hk : 0 < K) (hm : 0 < (X 0).v)
    (cap : 9*K*L^2 ≤ 2)
    (tail : 3*K*(-(X 0).d) ≤ 3*K*(X 0).v^2*L-2*(X 0).v^3) :
    Unimodal (profile P S V W X Y) :=
  criterion hc p s v w pv x y (massSlope hk hm cap tail)

theorem reversed (hc : CompleteUnit R)
    (p : PathMean P) (s : PathFactor S) (v : PathFactor V)
    (w : PathFactor W) (ps : ∀ r, 0 ≤ r → 0 < (S r).v)
    (x : Response X) (y : Response Y) (hk : 0 < K) (hm : 0 < (Y 0).v)
    (cap : 9*K*L^2 ≤ 2)
    (tail : 3*K*(-(Y 0).d) ≤ 3*K*(Y 0).v^2*L-2*(Y 0).v^3) :
    Unimodal (profile P S V W X Y) := by
  have e : profile P S V W X Y = profile P V S W Y X := funext (fun r => swap r _ _ _ _ _ _)
  rw [e]
  exact threshold hc p v s w ps y x hk hm cap tail

#print axioms criterion
#print axioms threshold
#print axioms reversed
end Short
