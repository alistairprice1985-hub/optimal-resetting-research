import TransientStrict
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}


/-- Every nonempty subset of listed states has killing or a jump out.
    Predicates are only evaluated on listed states. -/
def Escapes (xs : List Nat) (A : Matrix R) : Prop :=
  ∀ P : Nat → Prop, (∃ i ∈ xs, P i) →
    ∃ i ∈ xs, P i ∧ (0 < act xs A (fun _ => 1) i ∨
      ∃ j ∈ xs, ¬ P j ∧ A i j < 0)

def Off (xs : List Nat) (A : Matrix R) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → A i j ≤ 0

theorem necessity (w : Works xs A) : Escapes xs A := by
  intro P hit
  obtain ⟨off,u,hu⟩ := w
  obtain ⟨i,hi,pi,lo⟩ := minOn xs u P hit
  refine ⟨i,hi,pi,?_⟩
  apply Classical.byContradiction
  intro hn
  have row : act xs A (fun _ => 1) i ≤ 0 := by
    have h : ¬ 0 < act xs A (fun _ => 1) i := fun h => hn (.inl h)
    grind
  have cut : act xs A (fun j => u j-u i*1) i ≤ 0 := by
    apply nonpos
    intro j hj
    by_cases same : i = j
    · subst j; grind
    have n := off i hi j hj same
    by_cases pj : P j
    · have := lo j hj pj
      exact mul_nonpos_of_nonneg_of_nonpos (by grind) n
    have k : ¬ A i j < 0 := fun h => hn (.inr ⟨j,hj,pj,h⟩)
    have z : A i j = 0 := by grind
    rw [z]; grind
  have key := actLin xs A u (fun _ => 1) (u i) i
  rw [key] at cut
  obtain ⟨p,h⟩ := hu i hi
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u i by grind) row
  grind

theorem coordinate (nd : xs.Nodup) (A : Matrix R) (x : Nat → R) (d : R)
    (j : Nat) (hj : j ∈ xs) (k : Nat) :
    act xs A (fun l => x l-d*(if l=j then 1 else 0)) k =
      act xs A x k - d*A k j := by
  rw [actLin xs A x (fun l => if l=j then 1 else 0)]
  have e : act xs A (fun l => if l=j then 1 else 0) k = A k j := by
    unfold act
    rw [single xs nd j hj]
    · simp only [if_true]; grind
    · intro i _ n; simp only [if_neg n]; grind
  rw [e]

theorem chooseStep {x y : R} (hx : 0 < x) (hy : 0 < y) (a : R) :
    ∃ d, 0 < d ∧ d < x ∧ d*a < y := by
  by_cases k : 0 < a
  · obtain ⟨d,p,h,l⟩ := smaller hx (mul_pos hy (inv_pos_iff.mpr k))
    exact ⟨d,p,h,(lt_mul_inv_iff_mul_lt _ _ k).mp l⟩
  obtain ⟨d,p,h,_⟩ := smaller hx hx
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by grind) (show a ≤ 0 by grind)
  exact ⟨d,p,h,by grind⟩

/-- A weak positive potential is made strict one predecessor at a time.
    The list ys contains every remaining non-strict coordinate. -/
theorem improve (nd : xs.Nodup) (off : Off xs A) (esc : Escapes xs A)
    (ys : List Nat) (u : Nat → R)
    (h : ∀ i ∈ xs, 0 < u i ∧ 0 ≤ act xs A u i ∧
      (act xs A u i = 0 → i ∈ ys ∧ act xs A (fun _ => 1) i = 0)) :
    Works xs A := by
  by_cases all : ∀ i ∈ xs, 0 < act xs A u i
  · exact ⟨off,u,fun i hi => ⟨(h i hi).1,all i hi⟩⟩
  have hit : ∃ i ∈ xs, act xs A u i = 0 := by
    apply Classical.byContradiction
    intro no
    apply all
    intro i hi
    have ne : act xs A u i ≠ 0 := fun e => no ⟨i,hi,e⟩
    have := (h i hi).2.1
    grind
  obtain ⟨i,hi,zi,out⟩ := esc (fun i => act xs A u i = 0) hit
  obtain ⟨iy,row⟩ := (h i hi).2.2 zi
  obtain ⟨j,hj,nj,edge⟩ := out.resolve_left (by grind)
  obtain ⟨pj,nnj,_⟩ := h j hj
  obtain ⟨d,pd,sd,bd⟩ := chooseStep pj (show 0 < act xs A u j by grind) (A j j)
  apply improve nd off esc (ys.erase i) (fun l => u l-d*(if l=j then 1 else 0))
  intro l hl
  rw [coordinate nd A u d j hj l]
  obtain ⟨pl,nnl,inv⟩ := h l hl
  by_cases eq : l=j
  · subst l; simp only [if_true]; grind
  simp only [if_neg eq]
  have n := off l hl j hj eq
  have m := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by grind) n
  refine ⟨by grind,by grind,?_⟩
  intro z
  have ne : l ≠ i := by
    intro e; subst l
    have := mul_neg_of_pos_of_neg pd edge
    grind
  obtain ⟨mem,r⟩ := inv (by grind)
  exact ⟨(List.mem_erase_of_ne ne).mpr mem,r⟩
termination_by ys.length
decreasing_by
  rw [List.length_erase_of_mem iy]
  cases ys with
  | nil => simp at iy
  | cons => simp

theorem graphIff (nd : xs.Nodup) (off : Off xs A) (row : Row xs A) :
    Works xs A ↔ Escapes xs A := by
  refine ⟨necessity,?_⟩
  intro esc
  exact improve nd off esc xs (fun _ => 1)
    (fun i hi => ⟨zero_lt_one,row i hi,fun e => ⟨hi,e⟩⟩)
#print axioms graphIff
end Transient
