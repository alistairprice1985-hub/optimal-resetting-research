import SwitchResidue
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}

variable {V : (Nat → R) → R → R → R} {A E : R → R}

def den (E : R → R) (c r : R) := E r*(1+c*r)

structure Shape (V : (Nat → R) → R → R → R) (A E : R → R) (H : R)
    (xs : List (Site R)) : Prop where
  base : ∀ r, 0≤r → 0≤A r ∧ A r≤H
  floor : ∀ r, 0≤r → 1≤E r ∧ 16*E r≤17
  initial : ∀ X, Cube X → ∀ c, 0<c → V X c 0=1
  value : ∀ X, Cube X → ∀ c, 0<c → ∀ r, 0≤r →
    (V X c r-1)*den E c r = A r+wave xs X r-E r*c*r

namespace Shape
variable (g : Shape V A E H (assembly ys j xs))
include g

theorem denLo (cp : 0<c) (rp : 0≤r) : 1≤den E c r := by
  have l := (g.floor r rp).1
  have := mul_nonneg (mul_nonneg (show 0≤E r by grind) (le_of_lt cp)) rp
  unfold den; grind

theorem denHi (u : Slice j ys xs H τ T) (rp : 0≤r) (ru : r≤4*j.a) :
    den E j.c r ≤ 10 := by
  have l := (g.floor r rp).2
  have d := u.charge
  have f := mul_le_mul_of_nonneg_left ru (le_of_lt u.head.cp)
  have := mul_le_mul_of_nonneg_right l (mul_nonneg (le_of_lt u.head.cp) rp)
  unfold Site.mass at d
  unfold den; grind

theorem cleared (u : Slice j ys xs H τ T) (q : Cube X) (rp : 0≤r) :
    (V X j.c r-1)*den E j.c r =
    A r+wave ys X r+wave xs X r+θ X j*bump j r-E r*j.c*r := by
  rw [g.value X q j.c u.head.cp r rp,splitWave]; grind

theorem falls (u : Slice j ys xs H τ T) (q : Cube X) (rp : j.cut<r)
    (tr : T r) (w : 6*(θ X j*bump j r) ≤ 5*j.c*r) :
    V X j.c r ≤ V X j.c 0 := by
  have p := le_of_lt (lt_trans u.head.dp rp)
  rw [g.initial X q j.c u.head.cp]
  apply (mul_le_mul_iff_of_pos_right (show 0<den E j.c r by have := g.denLo u.head.cp p; grind)).mp
  have k := u.delta q p (g.base _ p).1 (g.base _ p).2
  have := u.pen rp tr
  have := g.cleared u q p
  have := mul_le_mul_of_nonneg_right (g.floor _ p).1 (mul_nonneg (le_of_lt u.head.cp) p)
  have := mul_nonneg (le_of_lt u.head.cp) p
  grind

theorem outside (u : Slice j ys xs H τ T) (q : Cube X) (rp : j.cut<r)
    (tr : T r) (w : ¬Window j r) :
    V X j.c r ≤ V X j.c 0 := by
  have p := le_of_lt (lt_trans u.head.dp rp)
  apply g.falls u q rp tr
  have := (bumpPenalty u.head.toValid p).2 w
  have := mul_le_mul_of_nonneg_right (q.amp j).2 (bumpNN u.head.toValid p)
  grind

theorem cold (u : Slice j ys xs H τ T) (q : Cube X) (e : X j.id=0)
    (p : 0≤r) (w : Window j r) : V X j.c r ≤ V X j.c 0 := by
  have l : j.cut<r := by have := u.head.small; have := u.head.dp; have := w.1; grind
  apply g.falls u q l (u.head.limit _ p w.2)
  have := (bumpPenalty u.head.toValid p).1
  have := mul_nonneg (le_of_lt u.head.cp) p
  unfold θ; rw [e]; grind

theorem startBound (u : Slice j ys xs H τ T) (q : Cube X) (p : 0≤r) (l : r≤j.cut) :
    100*(V X j.c r-1) ≤ j.mass := by
  have ru : r≤4*j.a := by have := u.head.dp; have := u.head.small; grind
  have z := u.localError q p ru (g.base _ p).1 (g.base _ p).2
  have := u.slopeSmall p l
  have := mul_le_mul_of_nonneg_right (q.amp j).2 (bumpNN u.head.toValid p)
  have := g.cleared u q p
  have := mul_nonneg (mul_nonneg (show 0≤E r by have := g.floor _ p; grind) (le_of_lt u.head.cp)) p
  have := u.head.mp
  have := mul_le_mul_of_nonneg_right (g.denLo u.head.cp p) (le_of_lt u.head.mp)
  apply (mul_le_mul_iff_of_pos_right (show 0<den E j.c r by have := g.denLo u.head.cp p; grind)).mp
  grind

theorem hot (u : Slice j ys xs H τ T) (q : Cube X) (e : X j.id=1) :
    j.mass ≤ 100*(V X j.c j.a-1) := by
  have p := le_of_lt u.head.ap
  have z := (u.delta q p (g.base _ p).1 (g.base _ p).2).1
  have k := g.cleared u q p
  rw [show θ X j=5 by unfold θ; rw [e]; grind] at k
  have := bumpPeak u.head.toValid
  have := mul_le_mul_of_nonneg_right (g.floor _ p).2 (le_of_lt u.head.mp)
  have := u.head.mp
  have := mul_le_mul_of_nonneg_right (g.denHi u p (by grind)) (le_of_lt u.head.mp)
  apply (mul_le_mul_iff_of_pos_right (show 0<den E j.c j.a by have := g.denLo u.head.cp p; grind)).mp
  unfold Site.mass at *
  grind
end Shape
#print axioms Shape.hot
end Switch.Design
