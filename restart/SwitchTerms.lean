import SwitchRank
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {ms : List (Term R)} {j : Nat}

theorem mapped (nd : xs.Nodup) (σ : Nat → Nat) (l : xs.length=ys.length)
    (into : ∀ i ∈ xs, σ i ∈ ys)
    (inj : ∀ i j, i ∈ xs → j ∈ xs → σ i=σ j → i=j) : (xs.map σ).Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have p := List.perm_cons_erase (into i (by simp))
    rw [List.map_cons]
    apply List.Perm.trans _ p.symm
    apply List.Perm.cons
    apply ih nd
    · have := p.length_eq; simp at l this; omega
    · intro j hj
      have e := p.subset (into j (by simp [hj]))
      rcases List.mem_cons.mp e with g|g
      · have := inj j i (by simp [hj]) (by simp) g; grind
      exact g
    · intro j k hj hk
      exact inj j k (by simp [hj]) (by simp [hk])

def keep (ms : List (Term R)) (i : Nat) := ms.filter (fun m => decide (m.1 i=i))

theorem keepMem (m : Term R) : m ∈ keep ms i ↔ m∈ms ∧ m.1 i=i := by simp [keep]

theorem filterTotal {I : Type} (xs : List I) (p : I → Bool) (F : I → R) :
    total (xs.filter p) F = total xs (fun i => if p i then F i else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases e : p a <;> simp only [List.filter_cons,e,total,ih,if_true,Bool.false_eq_true,if_false] <;> grind

/-- Characterization of a signed list by its transposition action and its identity fiber. -/
structure Alt (xs : List Nat) (ms : List (Term R)) : Prop where
  sign : Signed xs ms
  good : ∀ m∈ms, valid xs m.1
  off : ∀ m∈ms, ∀ k, k∉xs → m.1 k=k
  root : ∀ F : Term R → R, ∀ T : Term R → R, (∀ m∈ms, m.1=id → T m=F m) →
    (∀ m∈ms, m.1≠id → T m=0) → total ms T=F (id,1)

theorem canonical (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (nd : xs.Nodup) : Alt xs (terms R xs) := by
  refine ⟨signed R xs nd,validTerms R xs nd,outside R xs nd,?_⟩
  induction xs with
  | nil =>
    intro F T u _
    rw [terms,total,total,u _ (by simp [terms]) rfl]; grind
  | cons i xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    intro F T u v
    rw [terms,totalAppend,ih nd F T
      (fun m h => u m (by simp [terms,h])) (fun m h => v m (by simp [terms,h]))]
    rw [vanish _ _ (by
      intro m h
      apply v m (by rw [terms]; exact List.mem_append.mpr (.inr h))
      obtain ⟨j,hj,w⟩ := List.mem_flatMap.mp h
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp w
      intro e
      have k := congrFun e i
      simp only [FirstStep.flip,if_true,id] at k
      have := (validTerms R xs nd m hm).1 j hj
      grind)]
    grind

theorem Alt.restrict (h : Alt (i::xs) ms) (ni : i ∉ xs) : Alt xs (keep ms i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj k hk ne
    have a := (h.sign j (by simp [hj]) k (by simp [hk]) ne).filter
      (fun m => decide (m.1 i=i))
    rw [List.filter_map] at a
    have p : (fun m : Term R => decide (m.1 i=i)) ∘ FirstStep.flip j k =
        (fun m : Term R => decide (m.1 i=i)) := by
      have u : i≠j := by grind
      have v : i≠k := by grind
      funext m; simp [FirstStep.flip,u,v]
    rw [p] at a
    exact a
  · intro m hm
    obtain ⟨v,k⟩ := keepMem m |>.mp hm
    obtain ⟨b,d⟩ := h.good m v
    refine ⟨?_,fun j z hj hz => d _ _ (by simp [hj]) (by simp [hz])⟩
    intro j hj
    rcases List.mem_cons.mp (b j (by simp [hj])) with e|e
    · have := d j i (by simp [hj]) (by simp) (e.trans k.symm); grind
    exact e
  · intro m hm j no
    obtain ⟨v,k⟩ := keepMem m |>.mp hm
    by_cases e : j=i
    · rw [e,k]
    exact h.off _ v j (by simp [e,no])
  intro F T u v
  unfold keep; rw [filterTotal]
  apply h.root F
  · intro m hm e
    have z : m.1 i=i := by rw [e]; rfl
    simp [z,u _ ((keepMem _).mpr ⟨hm,z⟩) e]
  intro m hm e
  by_cases z : m.1 i=i
  · simp [z,v _ ((keepMem _).mpr ⟨hm,z⟩) e]
  simp [z]

#print axioms Alt.restrict
end Switch
