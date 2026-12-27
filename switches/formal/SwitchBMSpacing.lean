import SwitchBMStrict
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

def moment (E : R → R) (μ : List (R×R)) (s : R) := mix μ (fun x => x*heat E x s)

theorem momentPos (e : Exponential E) (m : Law μ) (s : R) : 0<moment E μ s :=
  m.positive (fun _ l => mul_pos l (e.pos _))

theorem missD (e : Exponential E) (m : Law μ) (l : 0<x) :
    der (miss E μ) x=moment E μ x := by
  have h := congrFun (peakMiss e m.valid) x
  unfold peak topF at h
  have f : (fun a => a*atom E a x)=(fun a => (x*x*x)*(a*heat E a x)) := by
    funext; unfold atom; grind
  rw [f,mixScale] at h
  have t := mul_pos (mul_pos l l) l
  exact Board.scalarCancel t (by unfold moment; grind)

theorem contactEq (e : Exponential E) (m : Law μ) (cp : 0<c) (w : Min (loss E μ) c x) :
    x*scaleF c x*moment E μ x=2*transformF E μ x*miss E μ x := by
  have p := winnerPos e m cp w
  have h := (contact e m cp w rfl).2
  unfold mid at h
  rw [missD e m p] at h
  have a := congrArg (fun z => z*scaleF c x) h
  have b := congrArg (fun z => z*2*c*miss E μ x) (scoreEq e m cp p)
  dsimp only at a b; unfold scaleF miss at a b ⊢; grind

theorem kernelOrder (e : Exponential E) (l : x≤y) (a b : R) :
    0≤(a-b)*(heat E a x*heat E b y-heat E a y*heat E b x) := by
  unfold heat; rw [←e.add,←e.add]
  by_cases g : b≤a
  · have := mul_nonneg (show 0≤a-b by grind) (show 0≤y-x by grind)
    have := e.mono (show -a*y+ -b*x≤ -a*x+ -b*y by grind)
    exact mul_nonneg (by grind) (by grind)
  have := mul_nonneg (show 0≤b-a by grind) (show 0≤y-x by grind)
  have := e.mono (show -a*x+ -b*y≤ -a*y+ -b*x by grind)
  have := mul_nonneg (show 0≤b-a by grind) (show 0≤E (-a*y+ -b*x)-E (-a*x+ -b*y) by grind)
  grind

theorem momentOrder (e : Exponential E) (m : Valid μ) (l : x≤y) :
    moment E μ y*transformF E μ x≤moment E μ x*transformF E μ y := by
  induction μ with
  | nil => exact le_refl _
  | cons i μ ih =>
    let a := i.1
    let H := fun b => (a-b)*(heat E a x*heat E b y-heat E a y*heat E b x)
    have k := mixNN (f:=H) m.tail (fun _ _ => kernelOrder e l _ _)
    have j : mix μ H =
        (a*heat E a x*transformF E μ y-a*heat E a y*transformF E μ x)-
          (heat E a x*moment E μ y-heat E a y*moment E μ x) := by
      unfold transformF moment
      rw [←mixScale,←mixScale,←mixScale,←mixScale,←mixSub,←mixSub,←mixSub]
      apply mixEq; intros; unfold H; grind
    rw [j] at k
    have b := mul_nonneg (le_of_lt m.head.2) k
    have u := ih m.tail
    unfold a at b
    unfold moment transformF at b u ⊢
    simp only [mixCons]
    grind

theorem falls (e : Exponential E) (m : Law μ) (l : x<y) :
    transformF E μ y<transformF E μ x := by
  have v := m.positive (f:=fun a => heat E a x-heat E a y) (by
    intro a h
    have d := mul_lt_mul_of_pos_left l h
    have := e.strict (show -a*y< -a*x by grind); unfold heat; grind)
  rw [mixSub] at v
  unfold transformF; grind

theorem spacing (e : Exponential E) (m : Law μ) (cp : 0<c) (ca : c<a)
    (p : Min (loss E μ) a x) (q : Min (loss E μ) c y) :
    x*scaleF a x<y*scaleF c y := by
  have ap := lt_trans cp ca
  have xp := winnerPos e m ap p
  have yp := winnerPos e m cp q
  have g := contactEq e m ap p
  have h := contactEq e m cp q
  have l : x<y := by
    by_cases t : y<x
    · have := cheaper e m cp ca q.nonneg t (q.best _ p.nonneg)
      have := p.best _ q.nonneg; grind
    by_cases j : x=y
    · subst y
      have := mul_pos (mul_pos (mul_pos (mul_pos (show 0<a-c by grind) xp) xp) xp) (momentPos e m x)
      unfold scaleF at g h; grind
    grind
  have s := momentOrder e m.valid (le_of_lt l)
  have t := mul_le_mul_of_nonneg_left s (le_of_lt (mul_pos xp (scalePos ap x)))
  have u := falls e m l
  have v := mul_lt_mul_of_pos_left (show miss E μ x<miss E μ y by unfold miss; grind)
    (mul_pos (transformPos e m x) (transformPos e m y))
  have w := congrArg (fun z => z*transformF E μ y) g
  have z := congrArg (fun z => z*transformF E μ x) h
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (momentPos e m y) (transformPos e m x))).mp
  grind

#print axioms spacing
end Switch.BM
