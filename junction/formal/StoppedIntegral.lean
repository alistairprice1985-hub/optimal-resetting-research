import StoppedPartition
import StoppedMesh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol
variable {A : R → R}


theorem EnvelopeAll.minor (q : EnvelopeAll F G S) (hc : CompleteUnit R)
    (a : 0≤x) (b : x≤y) (m : ∀ u,x≤u → u≤y → t≤G u) :
    (y-x)*t≤F y-F x := by
  apply smallCost (B:=2*(y-x)+1)
  intro e i
  obtain ⟨C,B,p⟩:=q e i
  obtain ⟨n,h,k,j,u,v⟩:=equalStep hc i p.bound p.slope (show 0≤y-x by grind)
  have d:=p.drop a (le_trans a b) k u
  have r:=p.onMesh a k v (n:=n) (t:=t) (fun z l h => m z l (by grind))
  rw [j,show x+(y-x)=y by grind] at r
  grind (ematch := 0)

theorem EnvelopeAll.integral (q : EnvelopeAll F G S) (hc : CompleteUnit R) (a : 0≤t) :
    Integral G t (F t-F 0) := by
  constructor
  · intro s z
    clear a
    induction z with
    | start => grind
    | @step x y s v g u w ih =>
      have :=q.minor hc g.nn u w
      grind
  intro z u
  apply smallCost (B:=4*t+2)
  intro e i
  obtain ⟨C,B,p⟩:=q e i
  obtain ⟨n,h,k,j,y,v⟩:=equalStep hc i p.bound p.slope a
  have :=p.drop (le_refl _) a k y
  obtain ⟨s,r,d⟩:=p.sample k v n
  rw [j] at r d
  have :=u s r
  grind (ematch := 0)
#print axioms EnvelopeAll.integral

end Stopped
