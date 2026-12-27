import MomentsTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


/-- Select n positive roots up to b, sorted and repeated according to
    multiplicity. F j encodes a nonzero multiple of the jth derivative. -/
structure Roots (F : Nat → R → R) (n : Nat) (b : R) (x : Nat → R) : Prop where
  range : ∀ i, i < n → 0 < x i ∧ x i ≤ b
  mono : ∀ i j, i ≤ j → j < n → x i ≤ x j
  vanish : ∀ i j, i ≤ j → j < n → x i = x j → F (j-i) (x i) = 0

def Rolle (F : Nat → R → R) (n : Nat) (b : R) :=
  ∀ j, j+1 < n → ∀ x y, 0 < x → x < y → y ≤ b → F j x = 0 → F j y = 0 →
    ∃ z, x < z ∧ z < y ∧ F (j+1) z = 0

variable {F : Nat → R → R} {n : Nat} {x : Nat → R} {b : R}

theorem Roots.zero (h : Roots F n b x) {i : Nat} (hi : i < n) :
    F 0 (x i) = 0 := by
  simpa only [Nat.sub_self] using h.vanish i i (Nat.le_refl _) hi rfl

def Between (a y c : R) := a = y ∧ y = c ∨ a < y ∧ y < c

theorem descend (h : Roots F (n+1) b x) (r : Rolle F (n+1) b) (nn : 0 < n) :
    ∃ y, Roots (fun j => F (j+1)) n b y ∧ x 0 ≤ y 0 := by
  have hz : ∀ i : Nat, ∃ z, i < n →
      Between (x i) z (x (i+1)) ∧ F 1 z = 0 := by
    intro i
    by_cases hi : i < n
    · by_cases e : x i = x (i+1)
      · exact ⟨x i,fun _ => ⟨Or.inl ⟨rfl,e⟩,by
          simpa using h.vanish i (i+1) (by omega) (by omega) e⟩⟩
      have u := h.mono i (i+1) (by omega) (by omega)
      obtain ⟨z,a,c,v⟩ := r 0 (by omega) _ _ (h.range i (by omega)).1
        (show x i < x (i+1) by grind) (h.range (i+1) (by omega)).2
        (h.zero (by omega)) (h.zero (by omega))
      exact ⟨z,fun _ => ⟨Or.inr ⟨a,c⟩,v⟩⟩
    exact ⟨0,fun q => False.elim (hi q)⟩
  let y := fun i => Classical.choose (hz i)
  have aux : ∀ i, i < n → Between (x i) (y i) (x (i+1)) ∧ F 1 (y i) = 0 :=
    fun i => Classical.choose_spec (hz i)
  have u : ∀ i, i < n → x i ≤ y i ∧ y i ≤ x (i+1) := by
    intro i hi
    have := (aux i hi).1
    unfold Between at *
    grind
  refine ⟨y,⟨?_,?_,?_⟩,(u 0 nn).1⟩
  · intro i hi
    exact ⟨lt_of_lt_of_le (h.range i (by omega)).1 (u i hi).1,
      le_trans (u i hi).2 (h.range (i+1) (by omega)).2⟩
  · intro i j ij hj
    by_cases e : i = j
    · subst j; exact le_refl _
    exact le_trans (u i (by omega)).2
      (le_trans (h.mono (i+1) j (by omega) (by omega)) (u j hj).1)
  · intro i j ij hj eq
    by_cases e : i = j
    · subst j; simpa using (aux i hj).2
    have a := (aux i (by omega)).1
    have c := (aux j hj).1
    have m := h.mono (i+1) j (by omega) (by omega)
    have l : x i = y i ∧ y i = x (j+1) := by
      unfold Between at a c
      grind
    have z := h.vanish i (j+1) (by omega) (by omega) (l.1.trans l.2)
    rw [l.1,show j+1-i=j-i+1 by omega] at z
    exact z

theorem nodes (h : Roots F (n+1) b x) (r : Rolle F (n+1) b) :
    ∃ y, Nodes F (n+1) b y ∧ y 0 = x 0 := by
  induction n generalizing x F with
  | zero =>
    have ab := h.range 0 (by omega)
    refine ⟨fun i => if i=0 then x 0 else b,⟨by simpa using ab.1,by simp,?_,?_⟩,by simp⟩
    · intro i j ij hj; split <;> split <;> grind
    · intro j hj
      rw [show j=0 by omega]
      simpa using h.zero (i:=0) (by omega)
  | succ n ih =>
    obtain ⟨y,v,w⟩ := descend h r (by omega)
    obtain ⟨z,k,l⟩ := ih v (fun j hj => r (j+1) (by omega))
    refine ⟨fun i => Nat.casesOn i (x 0) z,⟨(h.range 0 (by omega)).1,k.last,?_,?_⟩,rfl⟩
    · intro i j ij hj
      cases j with
      | zero => rw [show i=0 by omega]; exact le_refl _
      | succ j =>
        cases i with
        | zero =>
          rw [←l] at w
          exact le_trans w (k.mono 0 j (by omega) (by omega))
        | succ i => exact k.mono i j (by omega) (by omega)
    · intro j hj
      cases j with
      | zero => exact h.zero (i:=0) (by omega)
      | succ j => exact k.zero j (by omega)

theorem rootCount {g : Nat → R → R} {U K L : R} {p : Nat}
    (h : Roots (J g) n b x) (r : Rolle (J g) n b)
    (d : Decreasing g n b) (init : g 0 (x 0) ≤ U)
    (hU : 0 < U) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (size : L ≤ 1023*K) (hp : K ≤ (2:R)^p)
    (lo : 2 ≤ n → Tail g n b U K L) : n ≤ 2*p+24 := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases kn : 2 ≤ n+1
    · obtain ⟨y,a,e⟩ := nodes h r
      exact dyadic hK size hp
        (obstruction hU hK hL (upper a d (by rw [e]; exact init)) (lo kn))
    omega

end Moments
