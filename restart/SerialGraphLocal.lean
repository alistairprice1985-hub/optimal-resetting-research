import SerialGraphKnots
import ChainExtrema

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace SerialGraph
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {n : Nat} {t r : R}

/-- The certified mean is also the limit of embedded event truncations. -/
theorem Ready.limit (ok : Ready H xs p n) (hc : CompleteUnit R)
    (lo : -1 ≤ t) (hi : t ≤ 1) (hr : 0 ≤ r) :
    let A := fun i j => H i j t
    let u := fun i => p i t
    Stopped xs (kernel A u r) ∧
    Converges (fun k => avg xs u (truncated xs (kernel A u r) (holding A r) k))
      (mean H xs p t r) :=
  eventLimit hc ok.distinct ok.norm (ok.valid t lo hi) hr

theorem orderedInsert {ks : List R} (ord : ks.Pairwise (· < ·))
    (x : R) (nx : x ∉ ks) :
    ∃ js : List R, js.Pairwise (· < ·) ∧ js.length=ks.length+1 ∧
    ∀ y, y ∈ js ↔ y=x ∨ y ∈ ks := by
  induction ks with
  | nil => exact ⟨[x],by simp,by simp,by simp⟩
  | cons a ks ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    have ne : x ≠ a := by intro e; exact nx (by simp [e])
    by_cases h : x < a
    · refine ⟨x::a::ks,List.pairwise_cons.mpr ⟨?_,ord⟩,rfl,by simp⟩
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · rw [e]; exact h
      · have := first y e; grind
    · obtain ⟨js,o,l,m⟩ := ih rest (fun hx => nx (by simp [hx]))
      refine ⟨a::js,List.pairwise_cons.mpr ⟨?_,o⟩,by simp [l],?_⟩
      · intro y hy
        rcases (m y).mp hy with e|e
        · grind
        · exact first y e
      · intro y; simp only [List.mem_cons,m]; grind

theorem orderedList {ks : List R} (distinct : ks.Nodup) :
    ∃ js : List R, js.Pairwise (· < ·) ∧ js.length=ks.length ∧
    ∀ y, y ∈ js ↔ y ∈ ks := by
  induction ks with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | cons a ks ih =>
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp distinct
    obtain ⟨js,ord,l,m⟩ := ih nd'
    obtain ⟨us,ou,lu,mu⟩ := orderedInsert ord a (fun h => notin ((m a).mp h))
    exact ⟨us,ou,by simp [lu,l],by intro y; rw [mu,m,List.mem_cons]⟩

theorem Ready.count (ok : Ready H xs p n) (hc : CompleteUnit R)
    (lo : -1 ≤ t) (hi : t ≤ 1)
    (nc : ∃ x, 0 < x ∧ mean H xs p t x ≠ mean H xs p t 0)
    (ks : List R) (distinct : ks.Nodup)
    (mins : ∀ x ∈ ks, 0 < x ∧ Critical.LocalMin (mean H xs p t) x)
    (z : Bool) (ep : z=true → Critical.LocalMin (mean H xs p t) 0) :
    2*ks.length+z.toNat+1 ≤ n := by
  obtain ⟨js,o,l,m⟩ := orderedList distinct
  have endp : z.toNat=0 ∨ (z.toNat=1 ∧ Critical.LocalMin (mean H xs p t) 0) := by
    cases z with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl,ep rfl⟩
  have h := localMinima hc H ok.smoothH xs ok.distinct p ok.smoothP ok.norm t
    (ok.valid t lo hi) nc js o (fun x hx => mins x ((m x).mp hx)) _ endp
  rw [l,ok.length] at h
  exact h

theorem localOfGlobal {f : R → R} {x : R} (h : Sharp.Minimizes f x) :
    Critical.LocalMin f x :=
  ⟨1,zero_lt_one,fun y hy _ _ => h.2 y hy⟩

/-- Saturation leaves no space for further local minima, even at zero. -/
theorem Ready.exactLocal (ok : Ready H xs p n) (hc : CompleteUnit R)
    (lo : -1 ≤ t) (hi : t ≤ 1)
    (nc : ∃ x, 0 < x ∧ mean H xs p t x ≠ mean H xs p t 0)
    (ks : List R) (distinct : ks.Nodup) (pos : ∀ x ∈ ks, 0 < x)
    (z : Bool) (sat : n=2*ks.length+z.toNat+1)
    (opt : ∀ x, Sharp.Minimizes (mean H xs p t) x ↔ x ∈ ks ∨ (z=true ∧ x=0)) :
    ∀ x, 0 ≤ x → (Critical.LocalMin (mean H xs p t) x ↔ x ∈ ks ∨ (z=true ∧ x=0)) := by
  have m (x : R) (hx : x ∈ ks) :=
    And.intro (pos x hx) (localOfGlobal ((opt x).mpr (.inl hx)))
  have e (h : z=true) := localOfGlobal ((opt 0).mpr (.inr ⟨h,rfl⟩))
  intro x hx
  refine ⟨?_,fun q => localOfGlobal ((opt x).mpr q)⟩
  intro localx
  by_cases zero : x=0
  · subst x
    have cnt := ok.count hc lo hi nc ks distinct m true (fun _ => localx)
    cases z with
    | true => exact .inr ⟨rfl,rfl⟩
    | false => simp only [Bool.toNat_true,Bool.toNat_false] at cnt sat; omega
  · by_cases mem : x ∈ ks
    · exact .inl mem
    · have cnt := ok.count hc lo hi nc (x::ks) (List.nodup_cons.mpr ⟨mem,distinct⟩)
        (by
          intro y hy
          rcases List.mem_cons.mp hy with h|h
          · subst y; exact ⟨by grind,localx⟩
          · exact m y h) z e
      rw [List.length_cons] at cnt
      omega

/-- One fixed graph realizes every distinct optimizer list of the
specified size. Exactly those rates are local minima as well. -/
theorem prescribedLocal (hc : CompleteUnit R) (k : Nat) (z : Bool)
    (nonempty : 1 ≤ k + z.toNat) :
    let N := 2*k+z.toNat+1
    ∃ a : R, 0 < a ∧ ∀ ks : List R, ks.length=k → ks.Nodup → (∀ x ∈ ks, 0 < x) →
      ∃ ws : List R, ws.length=N ∧ Ready (graph a N) (states N) (fixed ws) N ∧
      let f := mean (graph a N) (states N) (fixed ws) 0
      (∃ x, 0 < x ∧ f x ≠ f 0) ∧
      (∀ r, Sharp.Minimizes f r ↔ r ∈ ks ∨ (z=true ∧ r=0)) ∧
      ∀ r, 0 ≤ r → (Critical.LocalMin f r ↔ r ∈ ks ∨ (z=true ∧ r=0)) := by
  obtain ⟨a,ha,u⟩ := prescribed (R:=R) k z nonempty
  refine ⟨a,ha,?_⟩
  intro ks l distinct pos
  obtain ⟨ws,len,ok,w⟩ := u ks l pos
  obtain ⟨val,⟨x,hx,high⟩,opt⟩ := w 0
  let f := mean (graph a (2*k+z.toNat+1)) (states (2*k+z.toNat+1)) (fixed ws) 0
  have nc : ∃ y, 0 < y ∧ f y ≠ f 0 := by
    by_cases h : f 0=1
    · exact ⟨x,hx,by rw [h]; have hhigh : 1 < f x := high; grind⟩
    · have nz : z ≠ true := fun e => h ((val 0 (by grind)).2.mpr (.inr ⟨e,rfl⟩))
      have kpos : 1 ≤ k := by cases z <;> simp_all
      obtain ⟨y,hy⟩ : ∃ y, y ∈ ks := by
        cases ks with
        | nil => simp at l; omega
        | cons y ys => exact ⟨y,by simp⟩
      have yp := pos y hy
      have eq : f y=1 := (val y (by grind)).2.mpr (.inl hy)
      exact ⟨y,yp,by rw [eq]; exact Ne.symm h⟩
  exact ⟨ws,len,ok,nc,opt,ok.exactLocal hc (by grind) (by grind) nc ks distinct pos z
    (by rw [l]) opt⟩

#print axioms Ready.limit
#print axioms prescribedLocal
end SerialGraph
