import SwitchBMGap
import SwitchBMCount
import SwitchCapacity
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


def scaleF (c s : R) := 1+c*s*s
def score (E : R → R) (μ : List (R×R)) (c s : R) :=
  s*s*transformF E μ s / (scaleF c s * miss E μ s)
def loss (E : R → R) (μ : List (R×R)) (c s : R) := -score E μ c s

theorem scalePos (cp : 0<c) (x : R) : 0<scaleF c x := by
  have := factor cp (show 0≤x*x by by_cases v : 0≤x; exact mul_nonneg v v; have := mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind); grind); unfold scaleF; grind

theorem missPos (e : Exponential E) (m : Law μ) (l : 0<x) : 0<miss E μ x := by
  unfold miss; have := transformLt e m l; grind

theorem scoreEq (e : Exponential E) (m : Law μ) (cp : 0<c) (l : 0<x) :
    score E μ c x * (scaleF c x * miss E μ x)=x*x*transformF E μ x :=
  denom (mul_pos (scalePos cp _) (missPos e m l))

theorem scorePos (e : Exponential E) (m : Law μ) (cp : 0<c) (l : 0<x) : 0<score E μ c x := by
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (scalePos cp x) (missPos e m l))).mp
  rw [scoreEq e m cp l]
  have := mul_pos (mul_pos l l) (transformPos e m x); grind

theorem scoreZero (E : R → R) (μ : List (R×R)) (c : R) : score E μ c 0=0 := by
  unfold score; rw [Field.div_eq_mul_inv]; grind

theorem winnerPos (e : Exponential E) (m : Law μ) (cp : 0<c) (w : Min (loss E μ) c x) :
    0<x := by
  have d := w.best 1 (by grind)
  have l := w.nonneg
  unfold loss at d
  by_cases h : x=0
  · rw [h,scoreZero] at d; have := scorePos e m cp (show (0:R)<1 by grind); grind
  grind

theorem trade (e : Exponential E) (m : Law μ) (cp : 0<c) (ap : 0<a) (l : 0<x) :
    score E μ c x * scaleF c x=score E μ a x * scaleF a x := by
  have t := scoreEq e m cp l; have v := scoreEq e m ap l
  have d := missPos e m l
  have := (mul_le_mul_iff_of_pos_right d).mp (show score E μ c x*scaleF c x*miss E μ x ≤ score E μ a x*scaleF a x*miss E μ x by grind)
  have := (mul_le_mul_iff_of_pos_right d).mp (show score E μ a x*scaleF a x*miss E μ x ≤ score E μ c x*scaleF c x*miss E μ x by grind)
  grind

theorem cheaper (e : Exponential E) (m : Law μ) (cp : 0<c) (ca : c<a)
    (xp : 0≤x) (xy : x<y) (p : loss E μ c x≤loss E μ c y) :
    loss E μ a x<loss E μ a y := by
  unfold loss at p ⊢
  have yp := lt_of_le_of_lt xp xy
  have ap := lt_trans cp ca
  have px := scorePos e m cp yp
  have l : 0<x := by
    by_cases h : x=0
    · rw [h,scoreZero] at p; grind
    grind
  have g := trade e m cp ap l
  have h := trade e m cp ap yp
  have v := mul_pos px (mul_pos (show 0<a-c by grind)
    (mul_pos (show 0<y-x by grind) (show 0<y+x by grind)))
  have i := mul_nonneg (show 0≤score E μ c x-score E μ c y by grind)
    (le_of_lt (mul_pos (scalePos cp x) (scalePos ap y)))
  have j := mul_pos (scalePos ap x) (scalePos ap y)
  apply (mul_lt_mul_iff_of_pos_right j).mp
  have w := congrArg (fun z => z * scaleF a y) g
  have u := congrArg (fun z => z * scaleF a x) h
  dsimp only at w u
  unfold scaleF at *
  grind

theorem support (e : Exponential E) (m : Law μ) (cp : 0<c) (l : 0<x) (q : R) :
    gap (miss E μ) q (q*c+1) x =
      (q-score E μ c x)*(scaleF c x*miss E μ x) := by
  have h := scoreEq e m cp l
  unfold gap scaleF miss at *; grind

theorem contact (e : Exponential E) (m : Law μ) (cp : 0<c)
    (v : Min (loss E μ) c x) (t : q=score E μ c x) :
    gap (miss E μ) q (q*c+1) x=0 ∧ mid (miss E μ) (q*c+1) x=0 := by
  have l := winnerPos e m cp v
  have d := missNice e m.valid
  have h := d.gapN q (q*c+1)
  have z : gap (miss E μ) q (q*c+1) x=0 := by rw [support e m cp l,t]; grind
  refine ⟨z,?_⟩
  have b := localZero h.diff (Diff.const (1:R)) l (show x<x+1 by grind)
    (by intros; grind) (by
      intro y ly _
      rw [z,Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.inv_one]
      by_cases k : y=0
      · rw [k]; unfold gap miss transformF heat
        simp only [show ∀ x : R, -x*0=0 by intros; grind,e.zero,m.norm]; grind
      have u : 0<y := by grind
      have j := v.best _ ly; unfold loss at j
      rw [support e m cp u]
      have := mul_nonneg (show 0≤q-score E μ c y by grind)
        (le_of_lt (mul_pos (scalePos cp y) (missPos e m u))); grind)
  unfold Critical.W at b
  have w := d.first q (q*c+1) x
  unfold wr at w
  have j : x*mid (miss E μ) (q*c+1) x=0 := by grind
  have : x≠0 := by grind
  grind

#print axioms contact
end Switch.BM
