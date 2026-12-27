import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology
variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω}
variable {a b:ℝ} {n k:ℕ}

abbrev QTime := {q:ℚ // 0≤(q:ℝ)}
def timeOf (q:QTime) : ℝ := q.val
theorem timeNonneg (q:QTime) : 0≤timeOf q := q.property

variable {G D:Finset QTime} {Z:QTime→ℝ} {i j t u:QTime}

theorem leTime : timeOf i≤timeOf j ↔ i≤j := Rat.cast_le
theorem ltTime : timeOf i<timeOf j ↔ i<j := Rat.cast_lt

theorem betweenTime {s t:ℝ} (i:0≤s) (k:s<t) :
    ∃ q:QTime,s<timeOf q ∧ timeOf q<t := by
  obtain ⟨q,g,h⟩:=exists_rat_btwn k
  exact ⟨⟨q,i.trans g.le⟩,g,h⟩

/-- k ordered upcrossings of [a,b] using times in G. -/
def Crosses (Z:QTime→ℝ) (a b:ℝ) : ℕ → Finset QTime → Prop
  | 0,_ => True
  | k+1,G => ∃ i∈G,∃ j∈G,i<j ∧ Z i≤a ∧ b≤Z j ∧ Crosses Z a b k (G.filter (· < i))

/-- k completed upcrossings followed by one observation below a. -/
def Pending (Z:QTime→ℝ) (a b:ℝ) (k:ℕ) (G:Finset QTime) :=
  ∃ i∈G,Z i≤a ∧ Crosses Z a b k (G.filter (· < i))

theorem Crosses.mono (p:Crosses Z a b k G) (h:G⊆D) : Crosses Z a b k D := by
  induction k generalizing G D with
  | zero => trivial
  | succ k ih =>
    rw [Crosses] at p ⊢
    obtain ⟨i,v,j,y,l,e,f,w⟩:=p
    exact ⟨i,h v,j,h y,l,e,f,ih w (Finset.filter_subset_filter _ h)⟩

theorem prior (d:j≤t) :
    (insert t G).filter (· < j)=G.filter (· < j) := by
  ext u
  simp only [Finset.mem_filter,Finset.mem_insert]
  grind

theorem Crosses.last (p:Crosses Z a b (k+1) (insert t G)) (y:∀ v∈G,v<t) :
    Crosses Z a b (k+1) G ∨ (Pending Z a b k G ∧ b≤Z t) := by
  rw [Crosses] at p ⊢
  obtain ⟨i,v,j,d,l,e,f,w⟩:=p
  have h:j≤t:=by
    rcases Finset.mem_insert.mp d with rfl|u
    · exact le_rfl
    exact (y _ u).le
  have r:=(Finset.mem_insert.mp v).resolve_left (l.trans_le h).ne
  rw [prior (l.le.trans h)] at w
  rcases Finset.mem_insert.mp d with rfl|u
  · exact Or.inr ⟨⟨i,r,e,w⟩,f⟩
  exact Or.inl ⟨i,r,j,u,l,e,f,w⟩

theorem Pending.last (p:Pending Z a b k (insert t G)) (y:∀ v∈G,v<t) :
    Pending Z a b k G ∨ (Crosses Z a b k G ∧ Z t≤a) := by
  obtain ⟨i,v,e,w⟩:=p
  rcases Finset.mem_insert.mp v with rfl|d
  · rw [prior le_rfl] at w
    exact Or.inr ⟨w.mono (Finset.filter_subset _ _),e⟩
  rw [prior (y _ d).le] at w
  exact Or.inl ⟨i,d,e,w⟩

theorem measurableCrosses (Z:QTime→Ω→ℝ) (p:∀ i,Measurable (Z i))
    (a b:ℝ) (k:ℕ) (G:Finset QTime) :
    MeasurableSet {ω|Crosses (fun i=>Z i ω) a b k G} := by
  induction k generalizing G with
  | zero => simp [Crosses]
  | succ k ih =>
    simp only [Crosses,Set.setOf_exists,Set.setOf_and]
    refine MeasurableSet.iUnion ?_
    intro i
    refine (MeasurableSet.const _).inter ?_
    refine MeasurableSet.iUnion ?_
    intro j
    refine (MeasurableSet.const _).inter ?_
    exact (MeasurableSet.const _).inter ((measurableSet_le (p i) measurable_const).inter
      ((measurableSet_le measurable_const (p j)).inter (ih _)))

#print axioms Crosses.last
#print axioms measurableCrosses

end RealRestart.Transition

