import TransientGraph
import TransientExpectation
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}


/-- Mean holding time before the next reset or ordinary jump. -/
def holding (A : Matrix R) (r : R) (i : Nat) := (A i i+r)⁻¹

/-- The missing row mass ends the run. A reset to the current state
    counts as a jump with a fresh holding time. -/
def kernel (A : Matrix R) (p : Nat → R) (r : R) : Matrix R :=
  fun i j => (if i=j then 1 else 0) - holding A r i * reset A p r i j

theorem diagonal (w : Works xs A) (i : Nat) (hi : i ∈ xs) : 0 < A i i := by
  obtain ⟨off,u,hu⟩ := w
  apply Classical.byContradiction
  intro bad
  have eq : act xs A u i ≤ 0 := by
    apply nonpos
    intro j hj
    have e : A i j ≤ 0 := by
      by_cases ne : i = j
      · subst j; grind
      exact off i hi j hj ne
    have := (hu j hj).1
    exact mul_nonpos_of_nonneg_of_nonpos (by grind) e
  have := (hu i hi).2
  grind

theorem holdingPos (w : Works xs A) {r : R} (hr : 0 ≤ r) (i : Nat) (hi : i ∈ xs) :
    0 < holding A r i := by
  have := diagonal w i hi
  exact inv_pos_iff.mpr (by grind)

/-- Verification of the event probabilities without subtractive notation. -/
theorem probabilities (w : Works xs A) {r : R} (hr : 0 ≤ r)
    (p : Nat → R) (i : Nat) (hi : i ∈ xs) (j : Nat) :
    kernel A p r i j = holding A r i *
      ((if i=j then 0 else -A i j) + r*p j) := by
  have pos := diagonal w i hi
  have eq : holding A r i*(A i i+r)=1 := Field.inv_mul_cancel (by grind)
  unfold kernel reset shift
  by_cases e : i = j
  · subst j; simp only [if_true]; grind
  simp only [if_neg e]; grind

theorem actKernel (nd : xs.Nodup) (A : Matrix R) (p x : Nat → R) (r : R)
    (i : Nat) (hi : i ∈ xs) :
    act xs (kernel A p r) x i = x i - holding A r i * act xs (reset A p r) x i := by
  let f := fun j => x j*(if i=j then 1 else 0)
  let g := fun j => -(holding A r i)*(x j*reset A p r i j)
  have e : act xs (kernel A p r) x i = total xs (fun j => f j + g j) := by
    apply congrTotal
    intro j _
    unfold kernel f g; grind
  have z : total xs f = x i := by
    rw [single xs nd i hi f]
    · simp only [f,if_true]; grind
    · intro j _ ne; simp only [f,if_neg (Ne.symm ne)]; grind
  rw [e,plus,z]
  unfold g act
  rw [scale]; grind

theorem mass (nd : xs.Nodup) (A : Matrix R) (p : Nat → R)
    (norm : avg xs p (fun _ => 1)=1) (r : R) (i : Nat) (hi : i ∈ xs) :
    act xs (kernel A p r) (fun _ => 1) i =
      1-holding A r i*act xs A (fun _ => 1) i := by
  rw [actKernel nd A p _ r i hi,actReset,actShift nd _ _ _ i hi,norm]
  grind

theorem substochastic (nd : xs.Nodup) (w : Works xs A) (row : Row xs A)
    {p : Nat → R} (norm : avg xs p (fun _ => 1)=1)
    (pn : ∀ i ∈ xs, 0 ≤ p i) {r : R} (hr : 0 ≤ r) :
    Stopped xs (kernel A p r) := by
  constructor
  · intro i hi j hj
    rw [probabilities w hr p i hi]
    have h := holdingPos w hr i hi
    have q := mul_nonneg hr (pn j hj)
    apply mul_nonneg (by grind)
    by_cases e : i = j
    · rw [if_pos e]; grind
    have := w.1 i hi j hj e
    rw [if_neg e]; grind
  · intro i hi
    rw [mass nd A p norm r i hi]
    have h := holdingPos w hr i hi
    have := mul_nonneg (show 0 ≤ holding A r i by grind) (row i hi)
    grind

/-- From the graph escape criterion to the limit of the event-truncated
    expectation. The limit both solves and uniquely determines the
    first-step mean. No probability-space or sample-path axioms. -/
theorem embedded (hc : CompleteUnit R) (nd : xs.Nodup)
    (H : Degree.Mat R) (p : Nat → R → R) (t r : R)
    (off : Off xs (fun i j => H i j t)) (row : Row xs (fun i j => H i j t))
    (esc : Escapes xs (fun i j => H i j t))
    (norm : Degree.normalized p xs) (pn : ∀ i ∈ xs, 0 ≤ p i t) (hr : 0 ≤ r) :
    let A := fun i j => H i j t
    let u := fun i => p i t
    let K := kernel A u r
    let h := holding A r
    Stopped xs K ∧ ∃ x : Nat → R,
      (∀ i ∈ xs, 0 < x i ∧ x i = h i + act xs K x i ∧
        Converges (fun n => truncated xs K h n i) (x i)) ∧
      0 < avg xs u x ∧
      (∀ m, Solves H xs p t r m ↔ m = avg xs u x) ∧
      Converges (fun n => avg xs u (truncated xs K h n)) (avg xs u x) := by
  let A := fun i j => H i j t
  let u := fun i => p i t
  have w : Works xs A := (graphIff nd off row).mpr esc
  have s : avg xs u (fun _ => 1)=1 := by
    have e := norm t
    rw [blendTotal] at e
    exact e
  have k := worksReset nd w row s pn hr
  have st := substochastic nd w row s pn hr
  obtain ⟨x,hx⟩ := solve nd k (fun _ => 1)
  have px := positive nd k (x:=x) (fun i hi => by rw [hx i hi]; exact zero_lt_one)
  have fixed : ∀ i ∈ xs, x i = holding A r i + act xs (kernel A u r) x i := by
    intro i hi
    rw [actKernel nd _ _ _ _ i hi,hx i hi]
    grind
  obtain ⟨a,b⟩ := expectation hc st (holdingPos w hr) px fixed s pn
  refine ⟨st,x,fun i hi => ⟨px i hi,fixed i hi,a i hi⟩,avgPos _ _ s pn px,?_,b⟩
  obtain ⟨M,_,e⟩ := resolved nd H p t r w row norm pn hr
  have m := (e (avg xs u x)).mp ((equiv H xs p t r _).mpr ⟨x,rfl,hx⟩)
  intro y
  exact (e y).trans (by rw [m])

#print axioms embedded
end Transient
