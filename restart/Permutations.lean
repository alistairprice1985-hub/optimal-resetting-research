import FirstStep
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep
namespace Permutations
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

def terms (R : Type) [Field R] : List Nat → List (Term R)
  | [] => [(id,1)]
  | a::xs => terms R xs ++ xs.flatMap (fun j => (terms R xs).map (FirstStep.flip a j))

variable {R : Type} [Field R]

theorem invol (a i : Nat) : (FirstStep.flip a i : Term R → Term R) ∘ FirstStep.flip a i = id := by
  funext m
  apply Prod.ext
  · funext k
    simp only [Function.comp_apply,FirstStep.flip,id]
    grind
  · simp only [Function.comp_apply,FirstStep.flip,id]
    grind

theorem symm (a i : Nat) : (FirstStep.flip a i : Term R → Term R) = FirstStep.flip i a := by
  funext m
  apply Prod.ext
  · funext k
    simp only [FirstStep.flip]
    grind
  · rfl

theorem action {a i j : Nat} (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j) :
    (FirstStep.flip a i : Term R → Term R) ∘ FirstStep.flip a j = FirstStep.flip a j ∘ FirstStep.flip j i := by
  funext m
  apply Prod.ext
  · funext k
    simp only [Function.comp_apply,FirstStep.flip,if_neg ai,if_neg aj,if_neg ij,
      if_neg (Ne.symm ai),if_neg (Ne.symm ij),if_true]
    grind
  · rfl

theorem braid {a i j : Nat} (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j) :
    (FirstStep.flip a i : Term R → Term R) ∘ (FirstStep.flip a j ∘ FirstStep.flip a i) = FirstStep.flip i j := by
  funext m
  have e := congrFun (action aj ai (Ne.symm ij) (R:=R)) m
  simp only [Function.comp_apply] at e ⊢
  rw [e]
  exact congrFun (invol a i) (FirstStep.flip i j m)

theorem exchangeBlocks {I : Type} (a b c : List I) :
    (a ++ (b ++ c)).Perm (b ++ (a ++ c)) := by
  rw [←List.append_assoc, ←List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem block {a i : Nat} {t : List (Term R)} {xs : List Nat}
    (base : Signed xs t) (na : a ∉ xs) (mi : i ∈ xs)
    (j : Nat) (mj : j ∈ xs) (ne : i ≠ j) :
    ((t.map (FirstStep.flip a j)).map (FirstStep.flip a i)).Perm (t.map (FirstStep.flip a j)) := by
  have ai : a ≠ i := by intro e; subst i; contradiction
  have aj : a ≠ j := by intro e; subst j; contradiction
  rw [List.map_map,action ai aj ne,←List.map_map]
  exact (base j mj i mi (Ne.symm ne)).map _

def blocks (a : Nat) (t : List (Term R)) (ys : List Nat) :=
  ys.flatMap (fun j => t.map (FirstStep.flip a j))

theorem fixedBlocks {a i : Nat} {t : List (Term R)} {xs : List Nat}
    (base : Signed xs t) (na : a ∉ xs) (mi : i ∈ xs)
    (ys : List Nat) (sub : ∀ j ∈ ys, j ∈ xs) (no : i ∉ ys) :
    ((blocks a t ys).map (FirstStep.flip a i)).Perm (blocks a t ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons j ys ih =>
    have h : i ≠ j := by intro e; subst i; simp at no
    have h' : i ∉ ys := fun k => no (List.mem_cons.mpr (.inr k))
    change ((t.map (FirstStep.flip a j) ++ blocks a t ys).map _).Perm (_ ++ blocks a t ys)
    rw [List.map_append]
    exact (block base na mi j (sub j (by simp)) h).append
      (ih (fun k e => sub _ (List.mem_cons.mpr (.inr e))) h')

theorem moveBlocks {a i : Nat} {t : List (Term R)} {xs : List Nat}
    (base : Signed xs t) (na : a ∉ xs) (mi : i ∈ xs)
    (ys : List Nat) (sub : ∀ j ∈ ys, j ∈ xs) (nd : ys.Nodup) (hit : i ∈ ys) :
    ((t ++ blocks a t ys).map (FirstStep.flip a i)).Perm (t ++ blocks a t ys) := by
  induction ys with
  | nil => simp at hit
  | cons j ys ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have sub' : ∀ k ∈ ys, k ∈ xs := fun k h => sub _ (List.mem_cons.mpr (.inr h))
    change ((t ++ (t.map (FirstStep.flip a j) ++ blocks a t ys)).map _).Perm
      (t ++ (t.map (FirstStep.flip a j) ++ blocks a t ys))
    rcases List.mem_cons.mp hit with h|h
    · subst j
      rw [List.map_append,List.map_append,List.map_map,invol,List.map_id]
      exact (List.Perm.append_left _ (List.Perm.append_left _
        (fixedBlocks base na mi ys sub' no))).trans (exchangeBlocks _ _ _)
    · have ne : i ≠ j := by intro e; subst j; contradiction
      have p := exchangeBlocks t (t.map (FirstStep.flip a j)) (blocks a t ys)
      apply (p.map (FirstStep.flip a i)).trans
      rw [List.map_append]
      exact ((block base na mi j (sub j (by simp)) ne).append
        (ih sub' nd h)).trans p.symm

/-- The signed list is invariant up to reordering under every signed transposition. -/
theorem signed (R : Type) [Field R] (xs : List Nat) (nd : xs.Nodup) :
    Signed xs (terms R xs) := by
  induction xs with
  | nil => intro i h; simp at h
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have base := ih nd
    let T := terms R (a::xs)
    have head : ∀ i ∈ xs, (T.map (FirstStep.flip a i)).Perm T :=
      fun i hi => moveBlocks base no hi xs (fun _ h => h) nd hi
    intro i hi j hj ne
    change (T.map _).Perm T
    rcases List.mem_cons.mp hi with e|mi
    · subst i
      exact head j ((List.mem_cons.mp hj).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp hj with e|mj
    · subst j
      rw [symm i a]
      exact head i mi
    have ai : a ≠ i := by intro e; subst i; contradiction
    have aj : a ≠ j := by intro e; subst j; contradiction
    have h := (((head i mi).map (FirstStep.flip a j)).trans (head j mj)).map
      (FirstStep.flip a i)
    have k := h.trans (head i mi)
    rw [List.map_map (f:=FirstStep.flip a i) (g:=FirstStep.flip a j),
      List.map_map,braid ai aj ne] at k
    exact k

theorem splitMem {xs : List Nat} {a : Nat} {m : Term R}
    (h : m ∈ terms R (a::xs)) :
    m ∈ terms R xs ∨ ∃ j ∈ xs, ∃ u ∈ terms R xs, FirstStep.flip a j u = m := by
  simp only [terms,List.mem_append,List.mem_flatMap,List.mem_map] at h
  exact h

theorem outside (R : Type) [Field R] (xs : List Nat) (nd : xs.Nodup) :
    ∀ m ∈ terms R xs, ∀ k, k ∉ xs → m.1 k = k := by
  induction xs with
  | nil =>
    intro m h k _
    simp only [terms,List.mem_singleton] at h
    subst m; rfl
  | cons a xs ih =>
    intro m h k hk
    obtain ⟨_,nd⟩ := List.nodup_cons.mp nd
    have no : k ∉ xs := fun e => hk (List.mem_cons.mpr (.inr e))
    have ka : k ≠ a := fun e => hk (List.mem_cons.mpr (.inl e))
    rcases splitMem h with h|⟨j,mj,u,mu,rfl⟩
    · exact ih nd m h k no
    have kj : k ≠ j := by intro e; subst j; contradiction
    simp only [FirstStep.flip, if_neg ka,if_neg kj,ih nd u mu k no]

theorem extend {a : Nat} {xs : List Nat} {σ : Nat → Nat}
    (na : a ∉ xs) (fix : σ a = a) (h : valid xs σ) : valid (a::xs) σ := by
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · simp [fix]
    exact List.mem_cons.mpr (.inr (h.1 _ m))
  · intro j k hj hk e
    rcases List.mem_cons.mp hj with rfl|mj <;> rcases List.mem_cons.mp hk with rfl|mk
    · rfl
    · have := h.1 _ mk; grind
    · have := h.1 _ mj; grind
    · exact h.2 _ _ mj mk e

theorem flipValid {xs : List Nat} {a j : Nat} {m : Term R}
    (h : valid xs m.1) (ha : a ∈ xs) (hj : j ∈ xs) :
    valid xs (FirstStep.flip a j m).1 := by
  let τ := fun k => if k = a then j else if k = j then a else k
  have inτ : ∀ k ∈ xs, τ k ∈ xs := by
    intro k hk; unfold τ; grind
  have e : ∀ k, (FirstStep.flip a j m).1 k = m.1 (τ k) := by
    intro k; simp only [FirstStep.flip,τ]; grind
  constructor
  · intro k hk; rw [e]; exact h.1 _ (inτ k hk)
  · intro k l hk hl eq
    rw [e,e] at eq
    have z := h.2 _ _ (inτ k hk) (inτ l hl) eq
    unfold τ at z; grind

theorem validTerms (R : Type) [Field R] (xs : List Nat) (nd : xs.Nodup) :
    ∀ m ∈ terms R xs, valid xs m.1 := by
  induction xs with
  | nil => intro m h; simp [valid]
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have base : ∀ u ∈ terms R xs, valid (a::xs) u.1 :=
      fun u h => extend no (outside R xs nd u h a no) (ih nd u h)
    intro m h
    rcases splitMem h with h|⟨j,mj,u,mu,rfl⟩
    · exact base m h
    exact flipValid (base u mu) (by simp) (by simp [mj])

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem totalAppend {I : Type} (f : I → R) (xs ys : List I) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp only [List.nil_append,total]; grind
  | cons i xs ih =>
    simp only [List.cons_append,total,ih]
    grind

theorem unit (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (xs : List Nat) (nd : xs.Nodup) :
    det (fun _ _ _ => (0:R)) xs (terms R xs) 0 1 = 1 := by
  induction xs with
  | nil =>
    simp only [det,terms,blend,piece,prod]
    grind
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have h := ih nd
    let Z : Mat R := fun _ _ _ => 0
    let f := fun m : Term R => m.2*piece Z m (a::xs) 0 1
    have same : ∀ m ∈ terms R xs, f m = m.2*piece Z m xs 0 1 := by
      intro m hm
      have fix := outside R xs nd m hm a no
      have e : entries Z m.1 a 0 1 = 1 := by simp only [entries,Z,fix,if_true]; grind
      simp only [f,piece,prod,e]
      grind
    have van : ∀ m ∈ blocks a (terms R xs) xs, f m = 0 := by
      intro m hm
      obtain ⟨j,mj,r⟩ := List.mem_flatMap.mp hm
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp r
      have mem := (validTerms R xs nd u mu).1 _ mj
      have ne : u.1 j ≠ a := by intro k; rw [k] at mem; contradiction
      have e : entries Z (FirstStep.flip a j u).1 a 0 1 = 0 := by
        simp only [entries,Z,FirstStep.flip,if_true,if_neg ne]
        grind
      simp only [f,piece,prod,e]
      grind
    unfold det at h ⊢
    rw [blendTotal] at h ⊢
    change total (terms R xs ++ blocks a (terms R xs) xs) f = 1
    rw [totalAppend,vanish _ _ van,congrTotal _ f _ same]
    change total (terms R xs) (fun m => m.2*piece Z m xs 0 1) = 1 at h
    rw [h]
    grind

#print axioms signed
#print axioms outside
#print axioms validTerms
#print axioms unit
end Permutations
