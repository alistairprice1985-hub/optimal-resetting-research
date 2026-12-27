import SwitchBMExp
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}


private theorem mul_swap (a b : R) : a*b=b*a := by grind

theorem Top.pos (v : Top x p) (l : 0≤x) : 0<p := by
  have := v.upper _ (.singleton l); grind

theorem Top.unique (v : Top x p) (w : Top x q) : p=q := by
  have := v.least _ w.upper; have := w.least _ v.upper; grind

theorem Top.byMul (v : Top x p) (h : 0<a)
    (m : ∀ y, Split x y → y*a≤b) : p*a≤b := by
  have e := Critical.denom (x:=b) h
  have u := v.least (b/a) (fun y l => (mul_le_mul_iff_of_pos_right h).mp (by rw [e]; exact m y l))
  have := mul_le_mul_of_nonneg_right u (le_of_lt h); grind

theorem Top.mul (v : Top x p) (w : Top y q) (l : 0≤x) (m : 0≤y) :
    Top (x+y) (p*q) := by
  constructor
  · intro z h
    obtain ⟨a,b,e,f,g⟩ := h.cut l (by grind)
    rw [show x+y-x=y by grind] at f
    have := mul_le_mul_of_nonneg_right (v.upper _ e) (le_of_lt f.sign.2)
    have := mul_le_mul_of_nonneg_left (w.upper _ f) (le_of_lt (v.pos l))
    grind
  intro z h
  apply v.byMul (w.pos m)
  intro a b
  rw [mul_swap]
  exact w.byMul b.sign.2 (fun _ e => h _ (by rw [mul_swap]; exact b.append e))

theorem topZero : Top (0:R) 1 := by
  refine ⟨?_,fun _ h => h _ .nil⟩
  intro x h; have := h.tiny (by grind); grind

structure Exponential (E : R → R) : Prop where
  zero : E 0=1
  pos : ∀ x, 0<E x
  add : ∀ x y, E (x+y)=E x*E y
  lower : ∀ x, 1+x≤E x

theorem extension (hc : CompleteUnit R) (x : R) :
    ∃ p, 0<p ∧ 1+x≤p ∧ ∀ y q, 0≤y → 0≤x+y → Top y q → Top (x+y) (p*q) := by
  by_cases h : 0≤x
  · obtain ⟨p,u⟩ := supremum hc h
    exact ⟨p,u.pos h,u.upper _ (.singleton h),fun y q l _ m => u.mul m h l⟩
  have g : 0≤-x := by grind
  obtain ⟨p,u⟩ := supremum hc g
  have a := u.pos g
  have b : 1/p*p=1 := denom a
  refine ⟨1/p,?_,?_,?_⟩
  · apply (mul_lt_mul_iff_of_pos_right a).mp; grind
  · apply (mul_le_mul_iff_of_pos_right a).mp
    by_cases k : 0<1+x
    · rw [b,mul_swap]
      apply u.byMul k
      intro y v
      have z : (1+x)*y≤1 := by
        have : ∀ z p : R, Split z p → z<1 → (1-z)*p≤1 := by
          intro z p e; induction e with
          | nil => intros; grind
          | @step z p d l w ih =>
            intro m
            have := ih (by grind)
            have := mul_nonneg (mul_nonneg l (show 0≤d+z by have := w.sign; grind)) (le_of_lt w.sign.2)
            grind
        have := this _ _ v (by grind); grind
      grind
    have := mul_nonneg (show 0≤-(1+x) by grind) (le_of_lt a); grind
  intro y q l m e
  obtain ⟨d,w⟩ := supremum hc m
  have r := u.mul w g m
  rw [show -x+(x+y)=y by grind] at r
  have t := r.unique e
  have := congrArg (·*d) b
  rw [←t,show 1/p*(p*d)=d by grind]
  exact w

theorem existsExp (hc : CompleteUnit R) : ∃ E : R → R, Exponential E := by
  let E := fun x => Classical.choose (extension hc x)
  have p (x : R) := Classical.choose_spec (extension hc x)
  have act (x y q : R) (l : 0≤y) (b : 0≤x+y) (m : Top y q) :
      Top (x+y) (E x*q) := (p x).2.2 _ _ l b m
  have pos (x : R) : 0<E x := (p x).1
  refine ⟨E,?_,pos,?_,fun x => (p x).2.1⟩
  · have := act 0 0 1 (le_refl _) (by grind) topZero
    rw [Semiring.add_zero,Semiring.mul_one] at this
    exact this.unique topZero
  intro x y
  obtain ⟨a,l,h,m⟩ : ∃ a : R, 0≤a ∧ 0≤y+a ∧ 0≤x+y+a := by
    by_cases v : 0≤y
    · by_cases w : 0≤x+y
      · exact ⟨0,by grind⟩
      exact ⟨-(x+y),by grind⟩
    by_cases w : 0≤x
    · exact ⟨-y,by grind⟩
    exact ⟨-(x+y),by grind⟩
  obtain ⟨d,u⟩ := supremum hc l
  have w := act x (y+a) _ h (by grind) (act y a d l h u)
  rw [←Semiring.add_assoc,←Semiring.mul_assoc] at w
  exact Design.cancelR (u.pos l) ((act (x+y) a d l m u).unique w)

#print axioms existsExp
end Switch.BM
