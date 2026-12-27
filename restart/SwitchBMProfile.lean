import SwitchBMPulse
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

def arm (E : R → R) (b y x : R) := b*pulse E (y*x)/shade E x
def shadow (E : R → R) (d y x : R) := d*y*y*shade E (y*x)/shade E x

theorem armEq (e : Exponential E) (b y : R) (l : 0<x) :
    arm E b y x*shade E x=b*pulse E (y*x) := denom (shadePos e l)

theorem shadowEq (e : Exponential E) (d y : R) (l : 0<x) :
    shadow E d y x*shade E x=d*y*y*shade E (y*x) := denom (shadePos e l)

theorem tiny (p : 0<ε) (q : 0<a) : ∃ t, 0<t ∧ t<1 ∧ a*t<ε := by
  have d : ε/a*a=ε := denom q
  have h : 0<ε/a := by apply (mul_lt_mul_iff_of_pos_right q).mp; grind
  obtain ⟨t,l,u,v⟩ := smaller (zero_lt_one (R:=R)) h
  exact ⟨t,l,u,by have := mul_lt_mul_of_pos_right v q; grind⟩

theorem armPos (e : Exponential E) (bp : 0<b) (yp : 0<y) (l : 0<x) : 0<arm E b y x := by
  have h := mul_pos yp l
  apply (mul_lt_mul_iff_of_pos_right (shadePos e l)).mp
  rw [armEq e _ _ l]
  have := mul_pos bp (mul_pos (mul_pos h h) (e.pos (-(y*x))))
  unfold pulse; grind

theorem shadowBound (e : Exponential E) (dp : 0<d) (yp : 0<y) (u : y≤1) (l : 0<x) :
    0<shadow E d y x ∧ shadow E d y x≤d*y := by
  have h := mul_pos yp l
  have j := mul_pos dp yp
  have g := mul_pos j yp
  have z := mul_le_mul_of_nonneg_right u (le_of_lt l)
  have m := shadeLe e (show y*x≤x by grind)
  have w := mul_le_mul_of_nonneg_left m (le_of_lt g)
  have k := mul_le_mul_of_nonneg_left u (le_of_lt (mul_pos j (shadePos e l)))
  have := mul_pos g (shadePos e h)
  constructor
  · apply (mul_lt_mul_iff_of_pos_right (shadePos e l)).mp; rw [shadowEq e _ _ l]; grind
  apply (mul_le_mul_iff_of_pos_right (shadePos e l)).mp; rw [shadowEq e _ _ l]; grind

theorem armLow (e : Exponential E) (bp : 0<b) (yp : 0<y) (l : 0<x) :
    arm E b y x≤b*y*y*x*(1+x) := by
  have d := heatSmall e x 1
  unfold heat at d; rw [show -x*1= -x by grind] at d
  have m : x≤(1+x)*shade E x := by unfold shade; grind
  have p := mul_pos (mul_pos (mul_pos bp yp) yp) l
  have w := mul_le_mul_of_nonneg_left m (le_of_lt p)
  have u := e.strict (show -(y*x)<0 by have := mul_pos yp l; grind)
  rw [e.zero] at u
  have := mul_lt_mul_of_pos_left u (mul_pos p l)
  apply (mul_le_mul_iff_of_pos_right (shadePos e l)).mp
  rw [armEq e _ _ l]
  unfold pulse; grind

theorem armHigh (e : Exponential E) (_bp : 0<b) (yp : 0<y) (p : 0<ε) :
    ∃ t, 1<t ∧ ∀ x,t≤x → arm E b y x≤ε := by
  obtain ⟨u,l⟩ := (pulseFade e).scale (2*b) ε p
  obtain ⟨t,j,k⟩ := large 1 (u/y)
  refine ⟨t,j,?_⟩
  intro x v
  have h := mul_lt_mul_of_pos_right (lt_of_lt_of_le k v) yp
  rw [denom yp] at h
  have := (l (y*x) (by grind)).2
  have i : 0<x := by grind
  have := mul_le_mul_of_nonneg_left (shadeHalf e (show 1≤x by grind)) (le_of_lt p)
  apply (mul_le_mul_iff_of_pos_right (shadePos e i)).mp
  rw [armEq e _ _ i]
  grind

theorem shadeLarge (e : Exponential E) (p : 0<ε) :
    ∃ t, 1<t ∧ ∀ x,t≤x → 1≤(1+ε)*shade E x := by
  obtain ⟨w,m⟩ := (heatFade e (show (0:R)<1 by grind)).scale (1+ε) ε p
  obtain ⟨t,u,v⟩ := large 1 w
  refine ⟨t,u,?_⟩
  intro x l
  have h := (m x (by grind)).2
  dsimp only at h; unfold heat at h; rw [show -x*1= -x by grind] at h
  unfold shade; grind

#print axioms armLow
end Switch.BM
