import CountSmall
import CountShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

variable {m g S : Nat → R → R} {L h : R}

theorem splitAt {F : Nat → R → R} (r : Roots F n b x) (hk : 0 < K) (a : R) :
    ∃ k : Nat, k ≤ n ∧ (∀ i, i < k → K*x i < a^2) ∧
      (∀ i, k ≤ i → i < n → a^2 ≤ K*x i) := by
  induction n with
  | zero => exact ⟨0,by omega,by intros; omega,by intros; omega⟩
  | succ n ih =>
    by_cases e : K*x n < a^2
    · refine ⟨n+1,by omega,?_,by intros; omega⟩
      intro i hi
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (r.mono i n (by omega) (by omega)) (by grind)) e
    obtain ⟨k,l,d,t⟩ := ih ⟨fun i hi => r.range i (by omega),
      fun i j ij hj => r.mono i j ij (by omega),
      fun i j ij hj => r.vanish i j ij (by omega)⟩
    refine ⟨k,by omega,d,?_⟩
    intro i hi he
    by_cases f : i = n
    · subst i; grind
    exact t i hi (by omega)

theorem tailRoots {F : Nat → R → R} (r : Roots F n b x) (k : Nat) :
    Roots F (n-k) b (fun i => x (k+i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; exact r.range (k+i) (by omega)
  · intro i j ij hj; exact r.mono _ _ (by omega) (by omega)
  · intro i j ij hj e
    have t := r.vanish (k+i) (k+j) (by omega) (by omega) e
    rw [show k+j-(k+i)=j-i by omega] at t
    exact t

/-- The spectral gap is absent. L is the auxiliary truncation length
    from the survival proof, h is the small-rate cutoff. -/
structure SmallRates (m g : Nat → R → R) (n : Nat) (h K c L : R) : Prop where
  len : 0 ≤ L
  truncation : L*L ≤ 512000*K
  deriv : Ladder g (n+1)
  sign : ∀ j, j ≤ n+1 → ∀ t, 0 < t → t ≤ h → 0 ≤ g j t
  renewal : Renewal m g
  hit : ∀ t, 0 < t → t ≤ h → 0 < 1-t*g 0 t
  path : LowData m h K c
  survival : ∀ j, j ≤ n → SurvivalMoment g j h K c L

/-- Input from complex analysis for the selected zeros in the scaled band.
    The second option is for detection using the auxiliary function J. -/
def LargeRates (m : Nat → R → R) (n : Nat) (b K a Z A D : R) :=
  ∀ k, k ≤ n → ∀ u x, Roots (Stationary m) k b u →
    Scaled u x k K → Band x k a Z →
    Jensen x k Z A ∧
    (Blaschke x k Z a (A*D) ∨ ∃ S, Ladder S k ∧ ShiftBudget S m k a Z (A*D) K b)

theorem bandCount (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 1 ≤ 1024*a)
    (az : a ≤ Z) (hA : 1 ≤ A) (hd : 1 ≤ D) (endp : K*b ≤ Z^2)
    (der : Ladder m (n+1)) (large : LargeRates m n b K a Z A D)
    (l : k ≤ n) (r : Roots (Stationary m) k b u)
    (above : ∀ i, i < k → a^2 ≤ K*u i) :
    (k:R)^2 ≤ 400000*A^2*Z*D := by
  have choose : ∀ i : Nat, ∃ z, i < k → a ≤ z ∧ z ≤ Z ∧ z^2 = K*u i := by
    intro i
    by_cases hi : i < k
    · obtain ⟨z,w⟩ := root_interval hc (show 0 < a by grind) az (above i hi)
        (le_trans (mul_le_mul_of_nonneg_left (r.range i hi).2 (by grind)) endp)
      exact ⟨z,fun _ => w⟩
    exact ⟨0,fun t => False.elim (hi t)⟩
  let z := fun i => Classical.choose (choose i)
  have v : ∀ i, i < k → a ≤ z i ∧ z i ≤ Z ∧ (z i)^2 = K*u i :=
    fun i => Classical.choose_spec (choose i)
  have band : Band z k a Z := fun i hi => ⟨(v i hi).1,(v i hi).2.1⟩
  have eq : Scaled u z k K := fun i hi => (v i hi).2.2
  obtain ⟨je,bl⟩ := large k l u z r eq band
  rcases bl with w|⟨s,q,t⟩
  · exact direct ha az hA hd band je w
  exact shifted hc q (fun i hi => der i (by omega)) r (by grind) eq ha az hA hd band je t

theorem splitCount (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 1 ≤ 1024*a)
    (az : a ≤ Z) (hA : 1 ≤ A) (hd : 1 ≤ D) (endp : K*b ≤ Z^2)
    (cutoff : a^2 ≤ K*h) (der : Ladder m (n+1))
    (lowData : SmallRates m g n h K c L) (large : LargeRates m n b K a Z A D)
    (r : Roots (Stationary m) n b x) :
    ∃ i j : Nat, n = i+j ∧ (i:R)^4 ≤ 663552*K ∧ (j:R)^2 ≤ 400000*A^2*Z*D := by
  obtain ⟨i,hi,p,q⟩ := splitAt r (show 0 < K by grind) a
  refine ⟨i,n-i,by omega,?_,?_⟩
  · have e : Roots (Stationary m) i h x := by
      refine ⟨?_,fun s t st ht => r.mono s t st (by omega),
        fun s t st ht => r.vanish s t st (by omega)⟩
      intro s hs
      refine ⟨(r.range s (by omega)).1,?_⟩
      apply (mul_le_mul_iff_of_pos_left (show 0 < K by grind)).mp
      have := p s hs
      grind
    have d : Ladder g (i+1) := fun j hj => lowData.deriv j (by omega)
    exact small hc hk lowData.len lowData.truncation d (fun j hj => der j (by omega))
      (fun j hj => lowData.sign j (by omega)) lowData.renewal lowData.hit
      lowData.path (lowData.survival i hi) e
  · exact bandCount hc hk ha az hA hd endp der large (by omega)
      (tailRoots r i) (fun j hj => q (i+j) (by omega) (by omega))

#print axioms splitCount

end Count
