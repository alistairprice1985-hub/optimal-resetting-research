import SwitchBMUpper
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


theorem compact (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) (cp : 0<c)
    (l : 0<a) (ab : a<b) :
    ∃ x, a≤x ∧ x≤b ∧ ∀ y, a≤y → y≤b → score E μ c y≤score E μ c x := by
  have g := ((Nice.id.mul .id).mul (transformNice e m.valid)).neg
  have h : Nice (scaleF c) := (Nice.const 1).add (((Nice.const c).mul .id).mul .id)
  obtain ⟨x,d,v,t⟩ := attain hc ab g (h.mul (missNice e m.valid))
    (fun y i _ => mul_pos (scalePos cp y) (missPos e m (lt_of_lt_of_le l i)))
  refine ⟨x,d,v,?_⟩
  intro y i j
  have := t y i j; unfold score
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv] at this ⊢
  grind

theorem heatSmall (e : Exponential E) (x s : R) :
    (1+x*s)*heat E x s≤1 := by
  have h := mul_le_mul_of_nonneg_right (e.lower (x*s)) (le_of_lt (e.pos (-x*s)))
  unfold heat
  rw [←e.add, show x*s + -x*s=0 by grind,e.zero] at h
  exact h

theorem mixLe (m : Valid μ) (d : ∀ i∈μ, f i.1≤g i.1) : mix μ f≤mix μ g := by
  induction μ with
  | nil => exact le_refl _
  | cons i μ ih =>
    rw [mixCons,mixCons]
    have := mul_le_mul_of_nonneg_left (d i (by simp)) (le_of_lt m.head.2)
    have := ih m.tail (fun _ l => d _ (by simp [l]))
    grind

theorem firstSite (m : Law μ) : ∃ a, 0<a ∧ ∀ i∈μ,a≤i.1 := by
  cases μ with
  | nil => exact False.elim (m.ne rfl)
  | cons i μ =>
    refine ⟨i.1,m.valid.head.1,?_⟩
    intro j h; rcases List.mem_cons.mp h with rfl|h
    · exact le_refl _
    exact le_of_lt ((List.pairwise_cons.mp m.ordered).1 _ h)

theorem tailBound (e : Exponential E) (m : Law μ) (l : 0<s) (cp : 0<c)
    (d : ∀ i∈μ,a≤i.1) : score E μ c s * a * scaleF c s≤s := by
  have z := mixLe (f:=fun x => (1+a*s)*heat E x s) (g:=fun _ => 1) m.valid (by
    intro i n
    have h := mul_nonneg (mul_nonneg (show 0≤i.1-a by have := d i n; grind)
      (le_of_lt l)) (le_of_lt (e.pos (-i.1*s)))
    have j := heatSmall e i.1 s
    unfold heat at *; grind)
  rw [mixScale,m.norm] at z
  change (1+a*s)*transformF E μ s≤1 at z
  have v := mul_le_mul_of_nonneg_left z (le_of_lt l)
  apply (mul_le_mul_iff_of_pos_right (missPos e m l)).mp
  have h := congrArg (fun z => z*a) (scoreEq e m cp l)
  dsimp only at h
  unfold miss at *; grind

theorem attained (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) (cp : 0<c) :
    ∃ x, Min (loss E μ) c x := by
  obtain ⟨a,p,h⟩ := firstSite m
  let v := score E μ c 1
  have vp : 0<v := scorePos e m cp (by grind)
  have z := mul_pos vp p
  obtain ⟨l,lp,t,u⟩ := smaller z (zero_lt_one (R:=R))
  have w := mul_pos z cp
  obtain ⟨b,hb,g⟩ := large 1 (1/(v*a*c))
  obtain ⟨x,d,_,j⟩ := compact hc e m cp lp (show l<b by grind)
  refine ⟨x,by grind,?_⟩
  intro y r
  unfold loss
  by_cases k : l≤y ∧ y≤b
  · have := j y k.1 k.2; grind
  have hv : v≤score E μ c x := j 1 (by grind) (by grind)
  by_cases q : y=0
  · rw [q,scoreZero]; grind
  have yp : 0<y := by grind
  have sp := scorePos e m cp yp
  have i := tailBound e m yp cp h
  unfold scaleF at i
  by_cases s : score E μ c y≤v
  · grind
  have za := mul_pos (show 0<score E μ c y-v by grind) p
  have zb := mul_pos (mul_pos sp p) (mul_pos (mul_pos cp yp) yp)
  have m0 : 1/(v*a*c)<y := by grind
  have m1 := mul_lt_mul_of_pos_right m0 w
  rw [denom w] at m1
  have := mul_lt_mul_of_pos_right m1 yp
  have := mul_pos za (mul_pos (mul_pos cp yp) yp)
  grind

#print axioms attained
end Switch.BM
