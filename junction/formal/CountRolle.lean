import MomentsLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}
theorem interlace {F : Nat → R → R} (h : Roots F (n+1) b x) (r : Rolle F (n+1) b) :
    ∃ y, Roots (fun j => F (j+1)) n b y ∧ ∀ i, i < n → x i ≤ y i ∧ y i ≤ x (i+1) := by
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
  refine ⟨y,⟨?_,?_,?_⟩,u⟩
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

/-- Existence in a prescribed positive interval, via minimization of
    (x²-t)² on the interval and the already checked Fermat lemma. -/
theorem root_interval (hc : CompleteUnit R) (ha : 0 < a) (ab : a ≤ b)
    (l : a^2 ≤ c) (r : c ≤ b^2) : ∃ x, a ≤ x ∧ x ≤ b ∧ x^2 = c := by
  by_cases eq : a = b
  · exact ⟨a,le_refl _,ab,by grind⟩
  have lt : a < b := by grind
  let f := fun x : R => x*x-c
  have d : Der f (fun x => 2*x) := by
    apply ((Der.id.mul Der.id).sub (Der.const c)).eq
    intro x; grind
  have dd := d.mul d
  obtain ⟨x,h,u,mn⟩ := dd.minimum hc ha lt
  have pos : 0 < x := by grind
  have lo : x^2 < c → False := by
    intro small
    have g : x < b := by grind
    obtain ⟨s,hs,sg⟩ := keepsign (show 0 < c-x*x by grind) (t:=(0:R))
      (by grind) zero_le_one (((Bdd.const (2*x)).add Bdd.rate).neg)
    obtain ⟨t,ht,tl,tr⟩ := smaller hs (show 0 < b-x by grind)
    have p := sg t (by grind) tl
    have q := mn (x+t) (by grind) (by grind)
    have y := mul_pos ht (show 0 < 2*x+t by grind)
    have z := mul_pos y (show 0 < (c-x*x)+(c-(x+t)*(x+t)) by grind)
    unfold f at q
    grind
  have hi : c < x^2 → False := by
    intro big
    have g : a < x := by grind
    obtain ⟨s,hs,sg⟩ := keepsign (show 0 < x*x-c by grind) (t:=(0:R))
      (by grind) zero_le_one ((Bdd.const (2*x)).add Bdd.rate)
    obtain ⟨t,ht,tl,tr⟩ := smaller hs (show 0 < x-a by grind)
    have p := sg (-t) (by grind) (by grind)
    have q := mn (x-t) (by grind) (by grind)
    have y := mul_pos ht (show 0 < 2*x-t by grind)
    have z := mul_pos y (show 0 < (x*x-c)+((x-t)*(x-t)-c) by grind)
    unfold f at q
    grind
  exact ⟨x,h,u,by grind⟩

variable {m S : Nat → R → R}

def velocity (m : Nat → R → R) := fun j x => ((j+1:Nat):R)*m (j+1) x

/-- Normalized coefficients of -S² m'. Their first shift represents S J
    up to nonvanishing order-dependent factors. -/
def weighted (S m : Nat → R → R) :=
  convolution (convolution S S) (velocity m)

theorem weightedDer (s : Ladder S n) (d : Ladder m (n+1)) :
    Ladder (weighted S m) n := by
  have c : Ladder (convolution S S) n := fun _ hi => convolution_der s s hi
  have u : Ladder (velocity m) n := by
    intro i hi
    apply ((Der.const ((i+1:Nat):R)).mul (d (i+1) (by omega))).eq
    intro y
    unfold velocity
    grind
  exact fun _ hj => convolution_der c u hj

theorem weightedZeros (S : Nat → R → R)
    (z : Roots (Stationary m) n b x) : Roots (weighted S m) n b x := by
  refine ⟨z.range,z.mono,?_⟩
  intro i j le hj e
  have h : ∀ k, k ≤ j-i → m (k+1) (x i) = 0 := by
    intro k hk
    have a := z.mono i (i+k) (by omega) (by omega)
    have b := z.mono (i+k) j (by omega) hj
    have w := z.vanish i (i+k) (by omega) (by omega) (by grind)
    unfold Stationary at w
    rw [show i+k-i=k by omega] at w
    exact w
  let F := fun l => convolution S S l (x i)*velocity m (j-i-l) (x i)
  have p : ∀ k, k ≤ j-i+1 → partialSum F k = 0 := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro t
      rw [partialSum,ih (by omega)]
      have v : F k = 0 := by
        unfold F velocity
        rw [h _ (by omega)]; grind
      grind
  exact p _ (by omega)

#print axioms weightedDer
end Count
