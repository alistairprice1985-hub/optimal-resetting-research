import CorrectPicture
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
def pref (T : R → Jet R) (y r : R) := y / den T y r

theorem dnum (u : Curve G) (v : Curve Y) (B : R) : Short.D (num G Y B) (num1 G Y B) := by
  apply ((Short.D.id.mul u.diff).add ((Short.D.const B).mul v.diff)).eq
  intro x _
  unfold num1
  grind

theorem ddnum (u : Curve G) (v : Curve Y) (B : R) : Short.D (num1 G Y B) (num2 G Y B) := by
  apply ((u.diff.add (Short.D.id.mul u.twice)).add ((Short.D.const B).mul v.twice)).eq
  intro x _
  unfold num2
  grind

theorem isolate {V W L : R} (h : 0 < V) (k : L*V=y*W) : L=y/V*W := by
  have j : V*(y/V)=y := ratio h
  have e : V*(y/V*W)=y*W := by rw [←Semiring.mul_assoc,j]
  apply le_antisymm
  all_goals apply (mul_le_mul_iff_of_pos_left h).mp
  all_goals rw [e]; grind

namespace Picture
variable (m : Picture J Z T G Y a b y B)
include m

theorem factor (l : 0 ≤ r) (u : r ≤ b) : (J r).v=pref T y r*num G Y B r :=
  isolate (m.dp r l u).1 (m.dp r l u).2

theorem jets (l : 0 ≤ r) (u : r ≤ b) :
    (J r).d=pref T y r*(num1 G Y B r+(J r).v*(T r).d) ∧
    (J r).dd=pref T y r*(num2 G Y B r+2*(J r).d*(T r).d+(J r).v*(T r).dd) := by
  obtain ⟨L,h,k⟩ := m.extension
  have f : Short.D (den T y) (fun t => 0-y*(T t).d) := by
    apply ((Short.D.const 1).sub ((Short.D.const y).mul m.tc.diff)).eq
    intros; grind
  let g := fun t => (J t).d*den T y t-y*(num1 G Y B t+(J t).v*(T t).d)
  have dg : Short.D (fun t => (J t).v*den T y t-y*num G Y B t) g := by
    apply ((m.jc.diff.mul f).sub ((Short.D.const y).mul (dnum m.gc m.yc B))).eq
    intros; unfold g; grind
  have z (t : R) (p : 0 ≤ t) (w : t<L) : g t=0 := by
    apply jetEq dg p w
    intro x i j
    rw [(k x i j).2]
    grind
  have ddg : Short.D g (fun t => (J t).dd*den T y t -
      y*(num2 G Y B t+2*(J t).d*(T t).d+(J t).v*(T t).dd)) := by
    apply ((m.jc.twice.mul f).sub ((Short.D.const y).mul
      ((ddnum m.gc m.yc B).add (m.jc.diff.mul m.tc.twice)))).eq
    intros; grind
  have t := lt_of_le_of_lt u h
  have i := z r l t
  have j := jetEq ddg l t z
  unfold g at i
  constructor
  all_goals apply isolate (k r l t).1
  all_goals grind

theorem originSlope : (J 0).d=y*(1+B*(Y 0).d+y*B*(T 0).d) := by
  have l := le_trans m.lo (le_of_lt m.lt)
  have d : pref T y 0=y := by
    have e := ratio (W:=y) (m.dp 0 (le_refl _) l).1
    change den T y 0*pref T y 0=y at e
    rw [show den T y 0=1 by unfold den; rw [m.t0]; grind] at e
    simpa only [Semiring.one_mul] using e
  rw [(m.jets (le_refl _) l).1,d,m.start,num1,m.g0]
  grind

#print axioms jets
end Picture
end Correct
