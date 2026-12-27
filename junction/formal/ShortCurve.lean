import ShortSlope
import ShortMean
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

variable {A H U V X Y : R → Jet R}

theorem Curve.add (a : Curve A) (b : Curve H) :
    Curve (fun r => YLow.add (A r) (H r)) :=
  ⟨a.diff.add b.diff,a.twice.add b.twice⟩

theorem Curve.mul (a : Curve A) (b : Curve H) :
    Curve (fun r => times (A r) (H r)) := by
  refine ⟨a.diff.mul b.diff,?_⟩
  apply ((a.twice.mul b.diff).add (a.diff.mul b.twice)).eq
  intro r hr
  simp only [times]
  grind

theorem clock : Curve (fun r : R => rate r) := ⟨D.id,D.const 1⟩

def strand (V W X : R → Jet R) : R → Jet R := fun r => junction r (V r) (W r) (X r)
def profile (P U V W X Y : R → Jet R) : R → Jet R :=
  fun r => YLow.mean r (P r) (U r) (V r) (W r) (X r) (Y r)

theorem Curve.strand {W : R → Jet R} (v : Curve V) (w : Curve W) (x : Curve X) :
    Curve (Short.strand V W X) := v.add (w.mul (clock.mul x))

theorem Curve.mean {W : R → Jet R} (p : Curve H) (s : Curve U) (v : Curve V)
    (w : Curve W) (x : Curve X) (y : Curve Y) : Curve (profile H U V W X Y) :=
  (p.add (s.mul x)).add ((v.strand w x).mul y)

def val (A : R → Jet R) := fun t => (A t).v
def grad (A : R → Jet R) := fun t => (A t).d
def sq (A : R → Jet R) := fun t => (A t).v*(A t).v

theorem gain (a : Curve A) (h : Curve H) :
    D (fun r => sq A r*grad H r) (fun r => (A r).v*twist (A r) (H r)) := by
  apply ((a.diff.mul a.diff).mul h.twice).eq
  intro r hr
  unfold twist
  grind

theorem profileLower {V : Jet R} (p : r ≤ 24*P.v) (s : Shape r S) (v : Shape r V)
    (w : Shape r W) (x1 : Small r x) (y1 : Tail y) (hr : 0 ≤ r) :
    r ≤ 24*(YLow.mean r P S V W x y).v := by
  have h1 := mul_nonneg (junctionShape hr v w x1).nonneg y1.nn
  have h2 := mul_nonneg s.nonneg x1.nn
  simp only [YLow.mean,YLow.interval,YLow.add,times]
  grind

#print axioms gain
#print axioms Curve.mean
end Short
