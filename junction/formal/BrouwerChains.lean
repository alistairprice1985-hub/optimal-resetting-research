import Std

/-! Simplicial cochains with coefficients in the two-element field.
Subdivision only requires a function on nonempty faces. No quotient
by permutation is needed because deletions preserve vertex order. -/
namespace Brouwer
variable {V : Type} {P Q : List V → Bool} {xs ys : List V} {a : V} {n k : Nat}

def cob : List V → (List V → Bool) → Bool
| [], _ => false
| a::xs, P => xor (P xs) (cob xs (fun ys => P (a::ys)))

theorem cob_zero (xs : List V) : cob xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [cob,ih]

theorem cob_xor (xs : List V) (P Q : List V → Bool) :
    cob xs (fun ys => xor (P ys) (Q ys)) = xor (cob xs P) (cob xs Q) := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    simp only [cob,ih]
    generalize P xs = p; generalize Q xs = q
    generalize cob xs (fun ys => P (x::ys)) = u
    generalize cob xs (fun ys => Q (x::ys)) = v
    cases p <;> cases q <;> cases u <;> cases v <;> rfl

theorem cob_cob (xs : List V) (P : List V → Bool) :
    cob xs (fun ys => cob ys P) = false := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih => simp only [cob,cob_xor,ih]; simp

def Cut (xs ys : List V) := ∃ u v a, xs=u++(a::v) ∧ ys=u++v

theorem Cut.len (h : Cut xs ys) : ys.length+1=xs.length := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h; simp; omega

theorem Cut.sub (h : Cut xs ys) : ys ⊆ xs := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h
  intro x b; simp at *; grind

theorem Cut.tail : Cut (a::xs) xs := ⟨[],xs,a,rfl,rfl⟩

theorem Cut.cons (h : Cut xs ys) : Cut (a::xs) (a::ys) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := h; exact ⟨a::u,v,b,rfl,rfl⟩

theorem Cut.missing (h : Cut xs ys) (nd : xs.Nodup) : ∃ a ∈ xs, a ∉ ys := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h
  simp only [List.nodup_append,List.nodup_cons] at nd
  exact ⟨a,by simp,by simp; grind⟩

theorem cob_congr (h : ∀ ys, Cut xs ys → P ys=Q ys) : cob xs P=cob xs Q := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    simp only [cob,h xs Cut.tail]
    exact congrArg _ (ih (fun ys s => h _ s.cons))

theorem cob_get (h : cob xs P=true) : ∃ ys, Cut xs ys ∧ P ys=true := by
  apply Classical.byContradiction; intro z
  have := cob_congr (P:=P) (xs:=xs) (Q:=fun _ => false)
    (by intro ys c; cases a : P ys; rfl; exact False.elim (z ⟨ys,c,a⟩))
  rw [cob_zero] at this
  simp_all

variable (center : List V → V)

def subdiv : Nat → List V → (List V → Bool) → Bool
| 0, xs, P => P xs
| k+1, xs, P => cob xs (fun ys => subdiv k ys (fun zs => P (center xs::zs)))

theorem subdiv_xor (k : Nat) (xs : List V) (P Q : List V → Bool) :
    subdiv center k xs (fun ys => xor (P ys) (Q ys)) =
      xor (subdiv center k xs P) (subdiv center k xs Q) := by
  induction k generalizing xs P Q with
  | zero => rfl
  | succ k ih =>
    simp only [subdiv,ih,cob_xor]

theorem chain (k : Nat) (xs : List V) (P : List V → Bool) :
    subdiv center (k+1) xs (fun ys => cob ys P) =
      cob xs (fun ys => subdiv center k ys P) := by
  induction k generalizing xs P with
  | zero =>
    simp only [subdiv,cob,cob_xor,cob_cob]
    simp
  | succ k ih =>
    rw [subdiv]
    simp only [cob,subdiv_xor,ih,cob_xor,cob_cob]
    simp

def mesh (k : Nat) : Nat → List V → (List V → Bool) → Bool
| 0, xs, P => P xs
| n+1, xs, P => subdiv center k xs (fun ys => mesh k n ys P)

theorem mesh_chain (k n : Nat) (xs : List V) (P : List V → Bool) :
    mesh center (k+1) n xs (fun ys => cob ys P) =
      cob xs (fun ys => mesh center k n ys P) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [mesh]
    simp only [ih]
    exact chain center k xs (fun ys => mesh center k n ys P)

def Every (A : V → Prop) (xs : List V) := ∀ x∈xs, A x

theorem Every.sub {A : V → Prop} (h : Every A xs) (s : ys ⊆ xs) : Every A ys :=
  fun _ b => h _ (s b)

def Stable (A : V → Prop) := ∀ xs, xs ≠ [] → Every A xs → A (center xs)

theorem subdiv_get (k : Nat) (xs : List V) (len : xs.length=k) (h : subdiv center k xs P=true) :
    ∃ ys, ys.length=k ∧ P ys=true ∧
      ∀ A, Stable center A → Every A xs → Every A ys := by
  induction k generalizing xs P with
  | zero => exact ⟨xs,len,h,fun _ _ a => a⟩
  | succ k ih =>
    rw [subdiv] at h
    obtain ⟨ys,s,c⟩ := cob_get h
    obtain ⟨zs,e,q,b⟩ := ih ys (by have := s.len; omega) c
    refine ⟨center xs::zs,by simp [e],q,?_⟩
    intro A t a x m
    rcases List.mem_cons.mp m with rfl|r
    · exact t xs (by intro l; simp [l] at len) a
    exact b A t (a.sub s.sub) _ r

theorem mesh_get (k n : Nat) (xs : List V) (len : xs.length=k) (h : mesh center k n xs P=true) :
    ∃ ys, ys.length=k ∧ P ys=true ∧
      ∀ A, Stable center A → Every A xs → Every A ys := by
  induction n generalizing xs with
  | zero => exact ⟨xs,len,h,fun _ _ a => a⟩
  | succ n ih =>
    rw [mesh] at h
    obtain ⟨ys,e,q,b⟩ := subdiv_get center _ _ len h
    obtain ⟨zs,j,l,t⟩ := ih ys e q
    exact ⟨zs,j,l,fun A s a => t A s (b A s a)⟩

/-- Test successive allowed-color sets. Level zero permits no vertex.
Level i+1 adds the points allowed to bear label i. -/
noncomputable def test (L : Nat → V → Prop) : Nat → List V → Bool
| 0, _ => true
| k+1, xs => by
  classical
  exact if Every (L (k+1)) xs then cob xs (test L k) else false

variable {L : Nat → V → Prop}

theorem test_true (h : test L (k+1) xs=true) :
    Every (L (k+1)) xs ∧ cob xs (test L k)=true := by
  rw [test] at h
  split at h <;> simp_all

theorem test_get (zero : ∀ a, ¬ L 0 a)
    (h : test L k xs=true) (i : Nat) (l : i<k) :
    ∃ x∈xs, L (i+1) x ∧ ¬ L i x := by
  induction k generalizing xs with
  | zero => omega
  | succ k ih =>
    obtain ⟨e,u⟩ := test_true h
    obtain ⟨ys,s,t⟩ := cob_get u
    by_cases v : i<k
    · obtain ⟨x,j,b⟩ := ih t v
      exact ⟨x,s.sub j,b⟩
    have : i=k := by omega
    subst i
    apply Classical.byContradiction
    intro bad
    have g : Every (L k) xs := by
      intro x m
      exact Classical.byContradiction (fun z => bad ⟨x,m,e x m,z⟩)
    cases k with
    | zero =>
      obtain ⟨a,b,c,j,_⟩ := s
      exact zero c (g c (by simp [j]))
    | succ k =>
      have j := cob_congr (P:=test L (k+1)) (Q:=fun ys => cob ys (test L k)) (xs:=xs)
        (by intro zs a; rw [test, if_pos (g.sub a.sub)])
      rw [j,cob_cob] at u
      contradiction

theorem mesh_eq (k n : Nat) (xs : List V) (len : xs.length=k)
    (h : ∀ ys, (∀ A, Stable center A → Every A xs → Every A ys) → P ys=Q ys) :
    mesh center k n xs P=mesh center k n xs Q := by
  induction n generalizing xs with
  | zero => exact h xs (fun _ _ a => a)
  | succ n ih =>
    rw [mesh,mesh]
    suffices w : ∀ P Q : List V → Bool,
        (∀ ys, ys.length=k → (∀ A, Stable center A → Every A xs → Every A ys) → P ys=Q ys) →
        subdiv center k xs P=subdiv center k xs Q from
      w _ _ (fun ys j b => ih ys j (fun zs s => h zs (fun A t a => s A t (b A t a))))
    intro P Q c
    by_cases u : subdiv center k xs P=subdiv center k xs Q
    · exact u
    have j : subdiv center k xs (fun ys => xor (P ys) (Q ys))=true := by
      rw [subdiv_xor]; revert u
      cases subdiv center k xs P <;> cases subdiv center k xs Q <;> simp
    obtain ⟨ys,l,q,b⟩ := subdiv_get center _ _ len j
    rw [c _ l b] at q; simp at q
end Brouwer
