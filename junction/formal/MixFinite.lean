import Mix
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Mix
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a q u v w : Nat → R} {Q m x y z r : R}
variable {n : Nat}

def cut (n : Nat) (u : Nat → R) (i : Nat) := if i<n then u i else 0

theorem finiteSum (nu : ∀ i, 0 ≤ u i) (last : ∀ i, n ≤ i → u i=0)
    (match' : ∀ i, i < n → u i=v i) : High.Sum u (Moments.partialSum v n) := by
  have base : Moments.partialSum v n = Moments.partialSum u n := by
    apply le_antisymm
    · exact Count.sum_mono (fun i hi => by rw [match' i hi]; exact le_refl _)
    · exact Count.sum_mono (fun i hi => by rw [match' i hi]; exact le_refl _)
  rw [base]
  refine ⟨?_,fun _ b => b n⟩
  intro k
  induction k with
  | zero =>
    rw [Moments.partialSum]
    exact Count.sum_nn (fun i _ => nu i)
  | succ k ih =>
    by_cases h : n ≤ k
    · rw [Moments.partialSum,last k h]; grind
    apply High.monot _ (show k+1 ≤ n by omega)
    intro i; rw [Moments.partialSum]; have := nu i; grind

def finite (n : Nat) (a q : Nat → R) (r : R) : Jet R :=
  ⟨Moments.partialSum (f a q r) n,-Moments.partialSum (g a q r) n,
   2*Moments.partialSum (j a q r) n⟩

/-- No completeness hypothesis is needed on the finite list. -/
theorem finite_response (n : Nat) (ha : ∀ i, i < n → 0 ≤ a i)
    (hq : ∀ i, i < n → 0 ≤ q i ∧ q i ≤ Q) :
    Response (finite n a q) := by
  have p (i : Nat) : 0 ≤ cut n a i := by
    unfold cut; split
    · next h => exact ha i h
    · exact le_refl _
  have h (i : Nat) : 0 ≤ cut n q i ∧ cut n q i ≤ 1+Q^2 := by
    have := sq_nonneg (a:=Q-1)
    have := sq_nonneg (a:=Q)
    unfold cut; split
    · next k => have := hq i k; grind
    · grind
  have total := finiteSum (v:=a) (n:=n) p
    (by intro i l; simp only [cut,if_neg (show ¬i<n by omega)])
    (by intro i l; simp only [cut,if_pos l])
  have d : Data (cut n a) (cut n q) (1+Q^2) (Moments.partialSum a n) :=
    ⟨p,h,total.1⟩
  apply response d
  intro r hr
  have e (i : Nat) (l : n ≤ i) : cut n a i = 0 := by
    simp only [cut,if_neg (show ¬i<n by omega)]
  refine ⟨?_,?_,Moments.partialSum (j a q r) n,rfl,?_⟩
  · apply finiteSum (n:=n) (v:=f a q r) (fun i => (d.nn hr i).1)
    · intro i l; unfold f; rw [e i l]; grind
    · intro i l; simp only [f,cut,if_pos l]
  · change High.Sum _ (- -Moments.partialSum (g a q r) n)
    rw [show - -Moments.partialSum (g a q r) n = Moments.partialSum (g a q r) n by grind]
    apply finiteSum (n:=n) (fun i => (d.nn hr i).2.1)
    · intro i l; unfold g f; rw [e i l]; grind
    · intro i l; simp only [g,f,cut,if_pos l]
  · apply finiteSum (n:=n) (fun i => (d.nn hr i).2.2)
    · intro i l; unfold j g f; rw [e i l]; grind
    · intro i l; simp only [j,g,f,cut,if_pos l]

#print axioms finite_response
end Short.Mix
