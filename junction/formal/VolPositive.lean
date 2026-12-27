import VolBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L x t : R} {f g h : R → R}

theorem positiveUp (hc : CompleteUnit R) (d : D f g) (hx : 0 ≤ x)
    (s : ∀ y, 0 < y → y < x → 0 ≤ g y) : f 0 ≤ f x := by
  obtain ⟨F,G,p,k⟩ := (D.const 0).sub d
  have b := p.decreases hc (show (0:R) < 0+1 by grind)
    (show 0+1 ≤ x+1 by grind) (by
      intro y l r
      have t := (k (y-1) (by grind)).2
      rw [show y-1+1=y by grind] at t
      have := s (y-1) (by grind) (by grind)
      grind)
  rw [(k 0 (le_refl _)).1,(k x hx).1] at b
  grind

theorem rightPositive (d : D f g) (hx : 0 ≤ x)
    (s : 0 < f x ∨ (0 ≤ f x ∧ 0 < g x)) :
    ∃ t, 0 < t ∧ ∀ y, x ≤ y → y ≤ x+t → 0 ≤ f y := by
  obtain ⟨a,b,w,j,k⟩ := d.jet x hx
  cases s with
  | inl p =>
    obtain ⟨v,q,l⟩ := keepsign p (t:=(0:R)) (le_refl _) zero_le_one
      ((Bdd.const (g x)).add (Bdd.rate.mul j))
    obtain ⟨t,h,i,u⟩ := smaller b q
    refine ⟨t,h,fun y c e => ?_⟩
    have z := k (y-x) (by grind) (by grind) (by grind)
    rw [show x+(y-x)=y by grind] at z
    have := l (y-x) (by grind) (by grind)
    grind
  | inr p =>
    obtain ⟨v,q,l⟩ := keepsign p.2 (t:=(0:R)) (le_refl _) zero_le_one j
    obtain ⟨t,h,i,u⟩ := smaller b q
    refine ⟨t,h,fun y c e => ?_⟩
    have z := k (y-x) (by grind) (by grind) (by grind)
    rw [show x+(y-x)=y by grind] at z
    have := mul_nonneg (show 0 ≤ y-x by grind) (le_of_lt (l (y-x) (by grind) (by grind)))
    grind

/-- Comparison for C and S: a nonnegative solution has nonnegative
curvature, so it cannot leave the initial positivity interval. -/
theorem positive (hc : CompleteUnit R) (hl : 0 < L)
    (d : D f g) (e : D g h)
    (s : 0 ≤ f 0) (t : 0 ≤ g 0) (p : 0 < f 0 ∨ 0 < g 0)
    (curv : ∀ x, Inside L x → 0 ≤ f x → 0 ≤ h x) :
    Nonneg L f := by
  let Z := fun z => Inside L z ∧ ∀ y, 0 ≤ y → y < z → 0 ≤ f y
  obtain ⟨z,⟨lo,hi⟩,ub,near⟩ := Coexist.sup hc hl Z
    ⟨⟨le_refl _,le_of_lt hl⟩,by intros; grind⟩ (fun _ q => q.1)
  have prior (y : R) (a : 0 ≤ y) (b : y < z) : 0 ≤ f y := by
    obtain ⟨u,hz,l⟩ := near (z-y) (by grind)
    exact hz.2 y a (by grind)
  have grad (y : R) (a : 0 ≤ y) (b : y ≤ z) : g 0 ≤ g y := by
    apply positiveUp hc e a
    intro v i j
    exact curv v ⟨le_of_lt i, by grind⟩ (prior v (le_of_lt i) (by grind))
  have atZ : 0 ≤ f z := le_trans s (positiveUp hc d lo
    (fun y a b => le_trans t (grad y (le_of_lt a) (le_of_lt b))))
  have extend : 0 < f z ∨ (0 ≤ f z ∧ 0 < g z) := by
    cases p with
    | inl k => exact Or.inl (lt_of_lt_of_le k (positiveUp hc d lo
        (fun y a b => le_trans t (grad y (le_of_lt a) (le_of_lt b)))))
    | inr k => exact Or.inr ⟨atZ,lt_of_lt_of_le k (grad z lo (le_refl _))⟩
  obtain ⟨u,pos,hx⟩ := rightPositive d lo extend
  have eq : z=L := by
    by_cases k : z < L
    · obtain ⟨r,i,j,v⟩ := smaller pos (show 0 < L-z by grind)
      have l := ub (z+r) ⟨⟨by grind,by grind⟩,by
        intro y a b
        by_cases q : y < z
        · exact prior y a q
        exact hx y (by grind) (by grind)⟩
      grind
    grind
  intro y q
  by_cases b : y < z
  · exact prior y q.1 b
  exact hx y (by have := q.2; grind) (by have := q.2; grind)

#print axioms positive
end Short.Vol
