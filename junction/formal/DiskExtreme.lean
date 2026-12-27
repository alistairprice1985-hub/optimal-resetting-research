import DiskCont
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f : Plane R}

theorem rect (p : 0 < r) (h : rad Z x y ≤ r^2) :
    Z-r ≤ x ∧ x ≤ Z+r ∧ -r ≤ y ∧ y ≤ r := by
  have u := sq_nonneg (a:=x-Z)
  have v := sq_nonneg (a:=y)
  unfold rad at h
  have s : ∀ t : R, t^2 ≤ r^2 → -r ≤ t ∧ t ≤ r := by
    intro t ht
    by_cases a : t < -r
    · have := mul_pos (show 0 < -t-r by grind) (show 0 < -t+r by grind); grind
    by_cases b : r < t
    · have := mul_pos (show 0 < t-r by grind) (show 0 < t+r by grind); grind
    grind
  have := s (x-Z) (by grind)
  have := s y (by grind)
  grind

theorem extreme (hc : CompleteUnit R) (p : 0 < r)
    (reg : ∀ x y, rad Z x y ≤ r^2 → Cont f x y) :
    ∃ x y, rad Z x y ≤ r^2 ∧ ∀ a b, rad Z a b ≤ r^2 → f a b ≤ f x y := by
  let I := {z : R × R // rad Z z.1 z.2 ≤ r^2}
  let V := fun (i : I) => f i.val.1 i.val.2
  let U := fun (i : I) x y => r^2 < rad Z x y ∨ f x y < V i
  have join : ∀ i j, ∃ k, ∀ x y, U i x y ∨ U j x y → U k x y := by
    intro i j
    by_cases h : V i ≤ V j
    · refine ⟨j,?_⟩; unfold U; grind
    refine ⟨i,?_⟩; unfold U; grind
  apply Classical.byContradiction
  intro bad
  have op : ∀ x y, ∃ i, Near x y (U i) := by
    intro x y
    by_cases t : r^2 < rad Z x y
    · have h : rad Z Z 0 ≤ r^2 := by have := sq_nonneg (a:=r); unfold rad; grind
      exact ⟨⟨(Z,0),h⟩,((radCont _).lower t).imp (fun _ _ v => Or.inl v)⟩
    have c : rad Z x y ≤ r^2 := by grind
    have l : ∃ i : I, f x y < V i := by
      apply Classical.byContradiction
      intro b
      apply bad
      refine ⟨x,y,c,?_⟩
      intro a w hw
      have v : ¬ f x y < f a w := fun z => b ⟨⟨(a,w),hw⟩,z⟩
      grind
    obtain ⟨i,m⟩ := l
    exact ⟨i,((reg _ _ c).upper m).imp (fun _ _ v => Or.inr v)⟩
  obtain ⟨i,s⟩ := box hc (show Z-r < Z+r by grind) (show -r < r by grind)
    U join (fun x y _ _ _ _ => op x y)
  have d := i.property
  obtain ⟨l,h,q,w⟩ := rect p d
  have t := s _ l h _ q w
  unfold U V at t
  grind

#print axioms extreme

end DiskProof
