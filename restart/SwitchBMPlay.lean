import SwitchBMPhysical
import SwitchBMSupport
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
variable {V : (Nat → R) → R → R → R}


theorem chooseSmall (p : 0<ε) (h : 0<H) (m : ∀ i∈js,0<i.cost) :
    ∃ s,0<s ∧ s<1 ∧ ∀ i∈js,i.cost*H*H*s<ε := by
  induction js with
  | nil => obtain ⟨s,l,u⟩ := between (zero_lt_one (R:=R)); exact ⟨s,l,u,by simp⟩
  | cons i js ih =>
    obtain ⟨s,l,u,j⟩ := ih (fun _ k => m _ (by simp [k]))
    have d := mul_pos (mul_pos (m i (by simp)) h) h
    obtain ⟨t,k,_,v⟩ := tiny p d
    obtain ⟨r,g,a,b⟩ := smaller l k
    refine ⟨r,g,by grind,?_⟩
    intro z y
    rcases List.mem_cons.mp y with rfl|y
    · exact lt_trans (mul_lt_mul_of_pos_left b d) v
    exact lt_trans (mul_lt_mul_of_pos_left a (mul_pos (mul_pos (m _ (by simp [y])) h) h)) (j _ y)

theorem normPos (B : Board R) (v : 0<s) : 0<B.a/(s*s) := by
  apply (mul_lt_mul_iff_of_pos_right (mul_pos v v)).mp
  rw [denom (mul_pos v v)]
  have := B.p.ap; grind

theorem play (hc : CompleteUnit R) (B : Board R) :
    ∃ s,0<s ∧ Game B (B.boardScore s) := by
  have h := lt_of_lt_of_le (lt_trans B.home.low B.home.lt) B.plan.le
  obtain ⟨s,v,u,g⟩ := chooseSmall B.ep h (fun i l => (B.plan.sound i l).positive)
  refine ⟨s,v,?_,?_⟩
  · intro i m x l d
    have cp := (B.plan.sound _ m).positive
    refine ⟨scaleF i.cost (s*x),?_,fun _ p => B.boardScoreEq p v l cp⟩
    have j := mul_pos cp (mul_pos v v)
    have := mul_le_mul_of_nonneg_left d (le_of_lt (mul_pos j l))
    have := mul_le_mul_of_nonneg_left d (le_of_lt (mul_pos j h))
    have := mul_lt_mul_of_pos_left u (mul_pos (mul_pos (mul_pos cp h) h) v)
    have := g i m
    have := mul_pos (mul_pos j l) l
    unfold Near scaleF; grind
  intro i m X p a b ap ab
  obtain ⟨x,l,r,w⟩ := BM.compact hc B.p.exp (B.law p v) (B.plan.sound _ m).positive
    (mul_pos v ap) (mul_lt_mul_of_pos_left ab v)
  have z : s*(x/s)=x := by have : x/s*s=x := denom v; grind
  refine ⟨x/s,(mul_le_mul_iff_of_pos_left v).mp (by grind),
    (mul_le_mul_iff_of_pos_left v).mp (by grind),?_⟩
  intro y f t
  unfold boardScore
  rw [z]
  exact mul_le_mul_of_nonneg_right (w _ (mul_le_mul_of_nonneg_left f (le_of_lt v))
    (mul_le_mul_of_nonneg_left t (le_of_lt v))) (le_of_lt (B.normPos v))

theorem crosses (B : Board R) (v : 0<s) (p : Cube X) :
    Crossing (neg (B.boardScore s) X) := by
  intro c a x y cp ca xp xy h
  unfold neg boardScore at *
  have q := B.normPos v
  have j := cheaper B.p.exp (B.law p v) cp ca (mul_nonneg (le_of_lt v) xp)
    (mul_lt_mul_of_pos_left xy v) (by
      unfold loss; apply (mul_le_mul_iff_of_pos_right q).mp; grind)
  unfold loss at j
  have := mul_lt_mul_of_pos_right j q; grind

theorem outsideBound (B : Board R) (v : 0<s) (p : Cube X)
    (m : i∈B.js) (l : 0≤x) (o : ¬B.On B.js x) :
    B.boardScore s X i.cost x≤3*B.ε := by
  by_cases z : x=0
  · subst x; unfold boardScore
    rw [show s*0=0 by grind,scoreZero]; have := B.ep; grind
  have y : 0<x := by grind
  have t := mul_pos v y
  have q := (B.plan.sound _ m).positive
  rw [B.boardScoreEq p v y q]
  exact B.outside o y (by unfold scaleF; have := mul_pos (mul_pos q t) t; grind) p

#print axioms play
end Board
end Switch.BM
