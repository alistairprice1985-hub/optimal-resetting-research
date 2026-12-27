import FirstStep

open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree
namespace Minimal
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Horner evaluation with at most n coefficients. -/
inductive Series : Nat → (R → R) → Prop
| zero : Series 0 (fun _ => 0)
| step {n : Nat} {p : R → R} (a : R) (prev : Series n p) :
    Series (n+1) (fun r => a + r*p r)

variable {n : Nat} {f q : R → R}

theorem freeze {g : Fn R} (hg : Fits n g) (t : R) : Series n (g t) := by
  obtain ⟨_,h⟩ := hg
  induction h with
  | zero => exact Series.zero
  | step a b _ _ ih => exact Series.step (a+t*b t) ih

def Regular (q : R → R) :=
  ∀ a : R, ∃ u : Fn R, Bdd u ∧ ∀ h, q (a+h) = q a + h*u 0 h

theorem Regular.mul (hf : Regular f) (hq : Regular q) : Regular (fun r => f r*q r) := by
  intro a
  obtain ⟨u,bu,eu⟩ := hf a
  obtain ⟨v,bv,ev⟩ := hq a
  refine ⟨_,(bu.mul ((Bdd.const (q a)).add (Bdd.rate.mul bv))).add
    ((Bdd.const (f a)).mul bv),?_⟩
  intro h
  dsimp only
  rw [eu,ev]
  grind

theorem regular (hf : Series n f) : Regular f := by
  induction hf with
  | zero => exact fun a => ⟨_,Bdd.const 0,by intros; grind⟩
  | @step n p c _ ih =>
    intro a
    obtain ⟨u,b,e⟩ := ih a
    refine ⟨_,(Bdd.const (p a)).add (((Bdd.const a).add Bdd.rate).mul b),?_⟩
    intro h
    dsimp only
    rw [e]
    grind

theorem divide (hf : Series (n+1) f) (a : R) :
    ∃ g, Series n g ∧ ∀ r, f r = f a + (r-a)*g r := by
  induction n generalizing f with
  | zero =>
    cases hf with
    | step c prev =>
      cases prev
      exact ⟨_,Series.zero,by intros; grind⟩
  | succ n ih =>
    cases hf with
    | @step _ p c prev =>
      obtain ⟨g,hg,e⟩ := ih prev
      refine ⟨_,Series.step (p a) hg,?_⟩
      intro r
      dsimp only
      rw [e r]
      grind

theorem cancel {a b : R} (ha : a ≠ 0) (h : a*b = 0) : b = 0 := by
  have e := Field.inv_mul_cancel ha
  calc
    _ = (a⁻¹*a)*b := by rw [e]; grind
    _ = a⁻¹*(a*b) := by grind
    _ = _ := by rw [h]; grind

theorem length_pos (hf : Series n f) (nz : ∃ r, f r ≠ 0) : 0 < n := by
  cases hf with
  | zero => obtain ⟨r,h⟩ := nz; exact False.elim (h rfl)
  | step => omega

theorem double (hf : Series n f) (nz : ∃ r, f r ≠ 0)
    (hq : Regular q) (pos : ∀ r, 0 ≤ r → 0 ≤ f r*q r)
    {a : R} (ha : 0 < a) (root : f a = 0) (den : q a ≠ 0) :
    ∃ k g, n = k+2 ∧ Series k g ∧ ∀ r, f r = (r-a)*(r-a)*g r := by
  cases n with
  | zero => have := length_pos hf nz; omega
  | succ n =>
    obtain ⟨g,hg,e⟩ := divide hf a
    have nz' : ∃ r, g r ≠ 0 := by
      obtain ⟨s,hs⟩ := nz
      exact ⟨s,fun h => hs (by rw [e,root,h]; grind)⟩
    obtain ⟨u,bu,eu⟩ := ((regular hg).mul hq) a
    have z : g a*q a = 0 := by
      apply fermat (t:=(0:R)) (by grind) zero_le_one ha bu
      intro h l _
      have k := pos (a+h) (by grind)
      rw [e,root] at k
      have t := eu h
      dsimp only at t
      calc
        0 ≤ _ := k
        _ = h*(g (a+h)*q (a+h)) := by grind
        _ = _ := by rw [t]
    have ga : g a = 0 := cancel den (by grind)
    cases n with
    | zero => have := length_pos hg nz'; omega
    | succ k =>
      obtain ⟨v,hv,d⟩ := divide hg a
      refine ⟨k,v,rfl,hv,?_⟩
      intro r
      rw [e,root,d,ga]
      grind

/-- The extra unit z counts the optional endpoint at zero.
    At each step the removed square is absorbed into the sign multiplier q.
    Thus no sign or invertibility is needed away from the selected roots. -/
theorem count (xs : List R) (nd : xs.Nodup)
    (z : Nat) (boundary : z = 0 ∨ (z = 1 ∧ f 0 = 0))
    (hf : Series n f) (nz : ∃ r, f r ≠ 0)
    (hq : Regular q) (pos : ∀ r, 0 ≤ r → 0 ≤ f r*q r)
    (roots : ∀ a ∈ xs, 0 < a ∧ f a = 0 ∧ q a ≠ 0) :
    2*xs.length + z + 1 ≤ n := by
  induction xs generalizing n f q with
  | nil =>
    simp only [List.length_nil]
    have hn := length_pos hf nz
    rcases boundary with h | ⟨h,b⟩
    · omega
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨g,hg,e⟩ := divide hf 0
      obtain ⟨r,hr⟩ := nz
      have := length_pos hg ⟨r,fun h => hr (by rw [e,b,h]; grind)⟩
      omega
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ha,fa,qa⟩ := roots a (by simp)
    obtain ⟨k,g,ek,hg,e⟩ := double hf nz hq pos ha fa qa
    let l := fun r => r-a
    have rl : Regular l := fun x => ⟨_, Bdd.const 1, by unfold l; intros; grind⟩
    have transfer : ∀ x, x ≠ a → f x = 0 → g x = 0 := by
      intro x ne h
      have hn : x-a ≠ 0 := by grind
      apply cancel hn
      apply cancel hn
      rw [e] at h
      grind
    have b : z = 0 ∨ (z = 1 ∧ g 0 = 0) := by
      rcases boundary with h|⟨h,f0⟩
      · exact .inl h
      exact .inr ⟨h,transfer 0 (by grind) f0⟩
    have ng : ∃ r, g r ≠ 0 := by
      obtain ⟨s,hs⟩ := nz
      exact ⟨s,fun h => hs (by rw [e,h]; grind)⟩
    have pg : ∀ x, 0 ≤ x → 0 ≤ g x*(l x*(l x*q x)) := by
      intro x hx
      have s := pos x hx
      rw [e] at s
      unfold l
      grind
    have rr : ∀ x ∈ xs, 0 < x ∧ g x = 0 ∧ l x*(l x*q x) ≠ 0 := by
      intro x hx
      obtain ⟨h,f0,q0⟩ := roots x (List.mem_cons.mpr (.inr hx))
      have ne : x ≠ a := fun he => no (he ▸ hx)
      have hn : l x ≠ 0 := by unfold l; grind
      exact ⟨h,transfer x ne f0,fun he => q0 (cancel hn (cancel hn he))⟩
    have := ih nd b hg ng (rl.mul (rl.mul hq)) pg rr
    rw [List.length_cons]
    omega

/-- Lower bound for a rational objective with a cleared polynomial identity.
    No division by a possibly vanishing denominator is used. -/
theorem rational (b q M : R → R) (hq : Series n q)
    (m : R) (hf : Series n (fun r => b r - m*q r))
    (cleared : ∀ r, 0 ≤ r → M r*q r = b r)
    (lower : ∀ r, 0 ≤ r → m ≤ M r)
    (witness : ∃ r, 0 ≤ r ∧ M r ≠ m ∧ q r ≠ 0)
    (xs : List R) (nd : xs.Nodup)
    (roots : ∀ r ∈ xs, 0 < r ∧ M r = m ∧ q r ≠ 0)
    (z : Nat) (endpoint : z = 0 ∨ (z = 1 ∧ M 0 = m)) :
    2*xs.length + z + 1 ≤ n := by
  apply count xs nd z _ hf _ (regular hq)
  · intro r hr
    have l := lower r hr
    have sq : 0 ≤ q r*q r := by
      by_cases h : 0 ≤ q r
      · exact mul_nonneg h h
      have := mul_nonneg (show 0 ≤ -q r by grind) (show 0 ≤ -q r by grind)
      grind
    have := mul_le_mul_of_nonneg_right l sq
    rw [←cleared r hr]
    grind
  · intro r hr
    obtain ⟨p,e,d⟩ := roots r hr
    refine ⟨p,?_,d⟩
    rw [←cleared r (by grind),e]
    grind
  · rcases endpoint with h|⟨h,e⟩
    · exact .inl h
    refine .inr ⟨h,?_⟩
    dsimp only
    rw [←cleared 0 (by grind),e]
    grind
  · obtain ⟨r,hr,ne,d⟩ := witness
    refine ⟨r,?_⟩
    intro bad
    have e := cleared r hr
    have u : q r*(M r-m) = 0 := by rw [←e] at bad; grind
    have := cancel d u
    grind

open FirstStep

/-- State-count necessity for any list of distinct strictly positive
    global minimizers, optionally together with the zero rate.
    A single off-level witness suffices to exclude the constant objective.
    The determinant need only be nonzero at that witness and the listed
    positive rates. Solvability gives the Cramer identity everywhere else. -/
theorem states (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms) (hm : ∀ a ∈ ms, valid xs a.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (t : R) (M : R → R)
    (sol : ∀ r, 0 ≤ r → Solves H xs p t r (M r))
    (m : R) (lower : ∀ r, 0 ≤ r → m ≤ M r)
    (witness : ∃ r, 0 ≤ r ∧ M r ≠ m ∧ det H xs ms t r ≠ 0)
    (rates : List R) (distinct : rates.Nodup)
    (optimal : ∀ r ∈ rates, 0 < r ∧ M r = m ∧ det H xs ms t r ≠ 0)
    (z : Nat) (endpoint : z = 0 ∨ (z = 1 ∧ M 0 = m)) :
    2*rates.length + z + 1 ≤ xs.length := by
  obtain ⟨hb,hq⟩ := degree H hH xs nd ms hm p hp norm
  have clear : ∀ r, 0 ≤ r → M r*A H xs ms p t r = B H xs ms p t r :=
    fun r hr => cleared H xs nd ms sg hm p t r _ (sol r hr)
  have nz : ∀ r, 0 ≤ r → det H xs ms t r ≠ 0 → A H xs ms p t r ≠ 0 := by
    intro r hr d h
    have e := clear r hr
    rw [h] at e
    have bz : B H xs ms p t r = 0 := by grind
    unfold A at h
    rw [bz] at h
    grind
  apply rational _ _ M (freeze hq t) m (freeze (hb.center hq m) t) clear lower _
    rates distinct _ z endpoint
  · obtain ⟨r,hr,ne,d⟩ := witness
    exact ⟨r,hr,ne,nz r hr d⟩
  · intro r h
    obtain ⟨hr,e,d⟩ := optimal r h
    exact ⟨hr,e,nz r (by grind) d⟩

#print axioms double
#print axioms count
#print axioms states
end Minimal
