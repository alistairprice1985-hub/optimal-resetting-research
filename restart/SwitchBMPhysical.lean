import SwitchBMLaunch
import SwitchBMValue
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {d ε u₀ v₀ : R}
open Switch.Design
variable {j i : Row R} {L T H δ : R} {js ks : List (Row R)} {X Y : Nat → R}
variable {cs : List R}
variable {B : Board R} {I : Type}
namespace Board
variable {P : (Nat → R) → R}


theorem launchScale (E : R → R) (v : 0<s) (y x : R) : heat E (y/s) (s*x)=E (-(y*x)) := by
  unfold heat; have : y/s*s=y := denom v
  rw [show -(y/s)*(s*x)= -(y*x) by grind]

theorem launchTop (B : Board R) (p : Cube X) (v : 0<s) (l : 0<x) :
    B.a*x*x*(transformF B.E (B.launch X s) (s*x)*B.bulk X)=B.num x X*shade B.E x := by
  unfold transformF num series baseline
  rw [B.mixLaunch p,launchScale _ v 1]
  have h := armEq B.p.exp B.a 1 l
  rw [show 1*x=x by grind] at h ⊢
  let u := fun i => B.mass X i*heat B.E (i.site/s) (s*x)
  have r : B.a*x*x*total B.js u=shade B.E x*total B.js (fun i => knob X i*B.beam x i) := by
    rw [←FirstStep.scale,←FirstStep.scale]
    apply congrTotal
    intro i _
    unfold u beam mass
    rw [launchScale _ v]
    have j := armEq B.p.exp B.b i.site l
    have k := B.p.eq
    unfold pulse at j
    grind
  unfold u at r
  unfold pulse at h
  grind

theorem launchBottom (B : Board R) (p : Cube X) (v : 0<s) (l : 0<x) :
    miss B.E (B.launch X s) (s*x)*B.bulk X=(1+B.extra x X)*shade B.E x := by
  have h : miss B.E (B.launch X s) (s*x)=
      mix (B.launch X s) (fun y => 1-heat B.E y (s*x)) := by
    rw [mixSub,(B.law p v).norm]; rfl
  rw [h,B.mixLaunch p,launchScale _ v 1,show 1*x=x by grind]
  let u := fun i => B.mass X i*(1-heat B.E (i.site/s) (s*x))
  have r : total B.js u=shade B.E x*B.extra x X := by
    unfold extra series
    rw [←FirstStep.scale]
    apply congrTotal
    intro i _
    unfold u drift mass
    rw [launchScale _ v]
    have j := shadowEq B.p.exp B.d i.site l
    unfold shade at j ⊢
    grind
  unfold u at r
  unfold shade at r ⊢
  grind

theorem scalarCancel (p : 0<a) (h : x*a=y*a) : x=y := by
  have : a≠0 := by grind
  grind

def boardScore (B : Board R) (s : R) (X : Nat → R) (c x : R) :=
  score B.E (B.launch X s) c (s*x)*(B.a/(s*s))

theorem boardScoreEq (B : Board R) (p : Cube X) (v : 0<s) (l : 0<x) (cp : 0<c) :
    B.boardScore s X c x=B.value (scaleF c (s*x)) x X := by
  have z : 1≤scaleF c (s*x) := by
    unfold scaleF; have h := mul_pos v l; have := mul_pos (mul_pos cp h) h; grind
  have t := B.launchTop p v l
  have r := B.launchBottom p v l
  have e := scoreEq B.p.exp (B.law p v) cp (mul_pos v l)
  have f := B.valueEq l z p
  have q : B.a/(s*s)*(s*s)=B.a := denom (mul_pos v v)
  apply scalarCancel (mul_pos (mul_pos (scalePos cp (s*x))
    (show 0<1+B.extra x X by have := (B.extraSmall l).1 _ p; grind)) (shadePos B.p.exp l))
  unfold boardScore
  let A := B.a/(s*s)
  let U := score B.E (B.launch X s) c (s*x)
  let W := scaleF c (s*x)
  calc
    _ = A*(U*(W*miss B.E (B.launch X s) (s*x)))*B.bulk X := by
      unfold A U W; grind
    _ = B.a*x*x*(transformF B.E (B.launch X s) (s*x)*B.bulk X) := by
      unfold U W A; rw [e]; grind
    _ = _ := by rw [t]; grind

#print axioms boardScoreEq
end Board
end Switch.BM
