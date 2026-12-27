import CorrectSample
import CorrectPass
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Convergent subsequence of physical profiles. The later contact and the
comparator prefactor are scaled by ε. Their limits may initially be zero. -/
structure Family (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → Sample R
  H : R
  D : R
  z : R
  v : R
  B : R
  α : R
  w : R
  q : R
  C : R
  L : R
  eLim : Lim (fun i => (f i).e) 0
  hLim : Lim (fun i => (f i).H) H
  dLim : Lim (fun i => (f i).D) D
  zLim : Lim (fun i => (f i).z) z
  vLim : Lim (fun i => (f i).v) v
  bLim : Lim (fun i => (f i).B) B
  aLim : Lim (fun i => (f i).exp.α) α
  wLim : Lim (fun i => (f i).exp.w) w
  qLim : Lim (fun i => (f i).exp.q) q
  cLim : Lim (fun i => (f i).C) C
  lLim : Lim (fun i => (f i).exp.C) L
  bp : 0 < B
  dp : 0 < D
  gp : 0 < q+w-α^2

namespace Family
variable (a : Family R)
def g := a.q+a.w-a.α^2

theorem small : Lim (fun i => (a.f i).b) 0 :=
  (a.eLim.mul a.zLim).congr (fun i => (a.f i).scale.symm) (by grind)

theorem pLim : Lim (fun i => (a.f i).exp.p) a.α := by
  apply (a.aLim.add (a.eLim.mul a.hLim)).congr
  · intro i
    have := (a.f i).exp.gap
    grind
  grind

theorem quadratic : Lim (fun i => (a.f i).g) a.g := by
  have l := ((a.qLim.add a.wLim).sub (a.aLim.mul a.pLim)).sub
    ((a.lLim.add (a.wLim.mul a.pLim)).mul a.small)
  exact l.congr (fun _ => rfl) (by unfold g; grind)

theorem slope : Lim (fun i => (a.f i).slope) a.D := by
  have q := a.dLim.mul (((Lim.const 1).sub ((a.eLim.mul a.hLim).mul a.small)).add
    (a.quadratic.mul a.small.sq))
  exact q.congr (fun _ => rfl) (by grind)

theorem uLim (hc : CompleteUnit R) : Lim (fun i => (a.f i).u) 0 :=
  shrinking (f:=fun i => (a.f i).toFrame) hc a.eLim
    (a.cLim.cube.mul a.hLim.sq) a.bLim a.vLim

theorem obstacle (hc : CompleteUnit R) : Obstacle a.H a.D a.g a.z a.v a.B := by
  refine ⟨a.vLim.nn (fun i => le_of_lt (a.f i).vp),a.zLim.nn (fun i => le_of_lt (a.f i).zp),
    a.gp,a.dp,a.bp,?_⟩
  intro x xp
  have u := a.uLim hc
  have j := (u.mul (Lim.const x)).up (show 0*x < 1 by grind)
  have k := a.hLim.rightLim a.slope a.quadratic a.zLim a.vLim a.bLim (a.qLim.add a.wLim) a.eLim x
  exact (u.leftLim x).le k (j.imp (fun i h => (a.f i).secant hc xp h))

theorem positive (hc : CompleteUnit R) :
    0<a.z ∧ 0<a.v ∧ 16*a.D^2*a.g ≤ a.B*a.H^4 :=
  ⟨(a.obstacle hc).rise.1,(a.obstacle hc).positive,(a.obstacle hc).interior⟩

theorem endpoint (hc : CompleteUnit R) (zero : Late (fun i => (a.f i).Zero)) :
    64*a.D^2*a.g ≤ 3*a.B*a.H^4 := by
  apply (a.obstacle hc).endpoint
  intro τ p u
  have j := a.hLim.costLim a.slope a.quadratic a.zLim a.vLim a.bLim a.eLim (a.uLim hc) τ
  exact (a.zLim.mul (Lim.const (1-τ))).le j (zero.imp (fun i q => (a.f i).endpoint hc q p u))
#print axioms positive
#print axioms endpoint
end Family
end Correct
