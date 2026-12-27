import BrouwerChains

namespace Brouwer
variable {V : Type} {L : Nat → V → Prop} {n m k i : Nat}

def frame (v : Nat → V) : Nat → List V
| 0 => []
| k+1 => v k :: frame v k

theorem frame_length (v : Nat → V) (k : Nat) : (frame v k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [frame,ih]

theorem frame_mem (v : Nat → V) {a : V} : a∈frame v k ↔ ∃ i, i<k ∧ a=v i := by
  induction k with
  | zero => simp [frame]
  | succ k ih =>
    rw [frame,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,l,t⟩)
      · exact ⟨k,by omega,h⟩
      exact ⟨i,by omega,t⟩
    rintro ⟨i,l,h⟩
    by_cases q : i=k
    · exact Or.inl (q ▸ h)
    exact Or.inr ⟨i,by omega,h⟩

theorem frame_nd (v : Nat → V) (inj : ∀ i j, v i=v j → i=j) (k : Nat) :
    (frame v k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [frame,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h; obtain ⟨i,l,p⟩ := (frame_mem v).mp h
    have := inj _ _ p; omega

/-- Parity form of Sperner's lemma for arbitrarily iterated face-center
subdivision. P j is a stable predicate on the face opposite vertex j. -/
theorem sperner (center : List V → V) (v : Nat → V) (inj : ∀ i j, v i=v j → i=j)
    (P : Nat → V → Prop) (stab : ∀ j, j<n → Stable center (P j))
    (vertex : ∀ i j, i<n → j<n → i≠j → P j (v i))
    (zero : ∀ x, ¬L 0 x) (top : ∀ x, L n x)
    (ban : ∀ j, j<n → ∀ x, P j x → L (j+1) x → L j x)
    (m : Nat) : mesh center n m (frame v n) (test L n)=true := by
  have low (x : V) (k : Nat) (l : k≤n) (h : ∀ j, k≤j → j<n → P j x) : L k x := by
    suffices w : ∀ u, k≤u → u≤n → L u x → L k x from w n l (by omega) (top x)
    intro u b t
    induction b with
    | refl => exact id
    | @step u b ih =>
      intro a; exact ih (by omega) (ban u t x (h u b t) a)
  suffices w : ∀ k, k≤n → mesh center k m (frame v k) (test L k)=true from w n (by omega)
  intro k t
  induction k with
  | zero =>
    clear t
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  | succ k ih =>
    have a := mesh_eq center (k+1) m (frame v (k+1)) (frame_length _ _)
      (P:=test L (k+1)) (Q:=fun ys => cob ys (test L k)) (by
        intro ys hull
        have q : Every (L (k+1)) ys := by
          intro x b
          apply low x _ t
          intro j s u
          apply hull (P j) (stab _ u) _ x b
          intro a h
          obtain ⟨i,d,rfl⟩ := (frame_mem v).mp h
          exact vertex i j (by omega) u (by omega)
        rw [test,if_pos q])
    rw [a,mesh_chain,frame,cob,ih (by omega)]
    suffices h : cob (frame v k) (fun ys => mesh center k m (v k::ys) (test L k))=false by
      rw [h]; rfl
    cases j : cob (frame v k) (fun ys => mesh center k m (v k::ys) (test L k))
    · rfl
    obtain ⟨ys,c,d⟩ := cob_get j
    obtain ⟨x,b,u⟩ := c.missing (frame_nd v inj k)
    obtain ⟨i,l,rfl⟩ := (frame_mem v).mp b
    obtain ⟨zs,_,z,hull⟩ := mesh_get center k m (v k::ys)
      (by have := c.len; rw [frame_length] at this; simp [this]) d
    obtain ⟨y,w,q,r⟩ := test_get zero z _ l
    apply False.elim
    apply r
    apply ban i (by omega) y _ q
    apply hull (P i) (stab _ (by omega)) _ y w
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact vertex _ _ t (by omega) (by omega)
    obtain ⟨j,b,rfl⟩ := (frame_mem v).mp (c.sub h)
    exact vertex _ _ (by omega) (by omega) (by intro e; subst j; exact u h)

#print axioms sperner
end Brouwer
