import Chain
/- The first-step equations imply the Cramer quotient.
   The only determinant-specific combinatorial assumption is that the signed
   list is carried to a permutation of itself by each signed column swap.
   No cofactor, Cramer or matrix-inverse identity is assumed. -/
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree
namespace FirstStep
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I J : Type}

def total (xs : List I) (f : I → R) : R :=
  match xs with
  | [] => 0
  | i :: ys => f i + total ys f

theorem congrTotal (xs : List I) (f g : I → R) (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total,total,h i (by simp),ih (fun j h' => h _ (List.mem_cons.mpr (.inr h')))]

theorem scale (xs : List I) (a : R) (f : I → R) :
    total xs (fun i => a*f i) = a*total xs f := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih => simp only [total,ih]; grind

theorem plus (xs : List I) (f g : I → R) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih => simp only [total,ih]; grind

theorem exchange (xs : List I) (ys : List J) (f : I → J → R) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons j ys ih => simp only [total]; grind
  | cons i xs ih =>
    simp only [total,ih]
    exact (plus ys (f i) (fun j => total xs (fun i => f i j))).symm

theorem perm {xs ys : List I} (h : xs.Perm ys) (f : I → R) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [total,ih]
  | swap a b xs => simp only [total]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem map (xs : List I) (g : I → I) (f : I → R) :
    total (xs.map g) f = total xs (fun i => f (g i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,total,ih]

theorem vanish (xs : List I) (f : I → R) (h : ∀ i ∈ xs, f i = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total, h i (by simp), ih (fun j hj => h _ (List.mem_cons.mpr (.inr hj)))]
    grind

theorem single (xs : List Nat) (nd : xs.Nodup) (i : Nat) (hi : i ∈ xs)
    (f : Nat → R) (h : ∀ j ∈ xs, j ≠ i → f j = 0) : total xs f = f i := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have k : ∀ l ∈ xs, l ≠ i → f l = 0 := fun l hl => h l (List.mem_cons.mpr (.inr hl))
    rw [total]
    rcases List.mem_cons.mp hi with e|hi
    · subst j
      have z := vanish xs f (fun l hl => k l hl (fun eq => no (eq ▸ hl)))
      grind
    · rw [ih nd hi k,h j (by simp) (by intro e; subst j; contradiction)]
      grind

theorem blendTotal (w : I → R → R) (G : I → Fn R) (xs : List I) (t r : R) :
    blend w G xs t r = total xs (fun i => w i t * G i t r) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [blend,total,ih]

theorem extract (v : Nat → Fn R) (i : Nat) (xs : List Nat)
    (nd : xs.Nodup) (hi : i ∈ xs) (t r : R) :
    prod v xs t r = v i t r*prod (replace v i (fun _ _ => 1)) xs t r := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with e|hi
    · subst j
      simp only [prod, prod_off v i xs no, replace, if_true]
      grind
    · have ne : j ≠ i := by intro e; subst j; contradiction
      have h := ih nd hi
      simp only [prod,replace,if_neg ne] at *
      grind

def flip (i j : Nat) (m : Term R) : Term R :=
  (fun k => if k = i then m.1 j else if k = j then m.1 i else m.1 k, -m.2)

/-- The usual signed permutation list has this invariance under each
    transposition of distinct columns in the state list. -/
def Signed (xs : List Nat) (ms : List (Term R)) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → (ms.map (flip i j)).Perm ms

def L (H : Mat R) (u j : Nat) (t r : R) :=
  H u j t + r*(if u = j then 1 else 0)

def K (H : Mat R) (xs : List Nat) (m : Term R) (i j : Nat) (t r : R) :=
  m.2 * subpiece H m xs i t r * L H (m.1 i) j t r

theorem paired (H : Mat R) (xs : List Nat) (nd : xs.Nodup)
    (i j : Nat) (hj : j ∈ xs) (ne : i ≠ j) (m : Term R) (t r : R) :
    K H xs (flip i j m) i j t r = -K H xs m i j t r := by
  let v := replace (entries H m.1) i (fun _ _ => 1)
  let w := replace (entries H (flip i j m).1) i (fun _ _ => 1)
  have same : replace w j (fun _ _ => 1) = replace v j (fun _ _ => 1) := by
    funext k
    by_cases a : k = j
    · simp [replace,a]
    by_cases b : k = i
    · simp [replace,w,v,b,ne]
    funext s y
    simp [replace,w,v,entries,flip,a,b]
  have a : w j t r = L H (m.1 i) j t r := by
    simp [w,replace,entries,flip,Ne.symm ne,L]
  have b : v j t r = L H (m.1 j) j t r := by
    simp [v,replace,entries,Ne.symm ne,L]
  have c : (flip i j m).1 i = m.1 j := by simp [flip]
  unfold K
  change (-m.2)*prod w xs t r*L H ((flip i j m).1 i) j t r =
    -(m.2*prod v xs t r*L H (m.1 i) j t r)
  rw [extract w j xs nd hj, extract v j xs nd hj, same, a,b,c]
  grind

theorem duplicate (H : Mat R) (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms)
    (i j : Nat) (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) (t r : R) :
    total ms (fun m => K H xs m i j t r) = 0 := by
  let f := fun m => K H xs m i j t r
  have h := perm (sg i hi j hj ne) f
  rw [map] at h
  have q : total ms (fun m => f (flip i j m)) = (-1)*total ms f := by
    rw [←scale]
    apply congrTotal
    intro m _
    dsimp only [f]
    rw [paired H xs nd i j hj ne]
    grind
  change total ms f = 0
  grind

theorem diagonal (H : Mat R) (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (i : Nat) (hi : i ∈ xs) (t r : R) :
    total ms (fun m => K H xs m i i t r) = det H xs ms t r := by
  unfold det
  rw [blendTotal]
  apply congrTotal
  intro m _
  unfold K piece subpiece
  rw [extract (entries H m.1) i xs nd hi]
  have h : entries H m.1 i t r = L H (m.1 i) i t r := rfl
  rw [h]
  grind

/-- Solve the column identity by summing the first-step equation for
    row σ(i) against the signed product with column i omitted. -/
theorem cramer (H : Mat R) (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms) (hm : ∀ m ∈ ms, valid xs m.1)
    (i : Nat) (hi : i ∈ xs) (t r b : R) (x : Nat → R)
    (eqs : ∀ u ∈ xs, total xs (fun j => x j * L H u j t r) = b) :
    b * column H xs ms i t r = x i * det H xs ms t r := by
  let f := fun m j => x j * K H xs m i j t r
  have left : b * column H xs ms i t r = total ms (fun m => total xs (f m)) := by
    unfold column
    rw [blendTotal,←scale]
    apply congrTotal
    intro m mem
    rw [← eqs _ ((hm m mem).1 _ hi)]
    rw [CommSemiring.mul_comm, ←scale]
    apply congrTotal
    intro j _
    unfold f K
    grind
  rw [left, exchange]
  rw [single xs nd i hi]
  · unfold f
    rw [scale,diagonal H xs nd ms i hi]
  · intro j hj ne
    unfold f
    rw [scale,duplicate H xs nd ms sg i j hi hj (Ne.symm ne)]
    grind

/-- The transient mean from each state is x; M averages these means.
    With H=-Q these equations are (rI-Q)x=(1+rM)1. -/
def Solves (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t r M : R) : Prop :=
  ∃ x : Nat → R, total xs (fun i => p i t*x i) = M ∧
    ∀ u ∈ xs, total xs (fun j => x j * L H u j t r) = 1+r*M

theorem cleared (H : Mat R) (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (t r M : R) (sol : Solves H xs p t r M) :
    M*A H xs ms p t r = B H xs ms p t r := by
  obtain ⟨x,avg,eqs⟩ := sol
  have h : (1+r*M)*B H xs ms p t r = det H xs ms t r * M := by
    unfold B
    rw [blendTotal]
    conv => rhs; rw [←avg]
    rw [←scale,←scale]
    apply congrTotal
    intro i hi
    have g := cramer H xs nd ms sg hm i hi t r _ x eqs
    calc
      _ = p i t * ((1+r*M)*column H xs ms i t r) := by grind
      _ = _ := by rw [g]; grind
  unfold A
  grind

/-- Solvability in a sufficiently small nonnegative square suffices.
    Local nonvanishing of A is proved from the critical determinant. -/
theorem ratio (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0)
    (M : Fn R) (ρ : R) (hρ : 0 < ρ)
    (sol : ∀ t r, 0 ≤ t → t < ρ → 0 ≤ r → r < ρ → Solves H xs p t r (M t r)) :
    ∃ δ : R, 0 < δ ∧ ∀ t r, 0 ≤ t → t < δ → 0 ≤ r → r < δ →
      A H xs ms p t r ≠ 0 ∧ M t r = B H xs ms p t r / A H xs ms p t r := by
  obtain ⟨_,dq,hq⟩ := degree H hH xs nd ms hm p hp norm
  have e : A H xs ms p 0 0 ≠ 0 := by unfold A; grind
  obtain ⟨d,hd,u⟩ := Chain.near hq e
  obtain ⟨δ,hδ,h1,h2⟩ := smaller hρ hd
  refine ⟨δ,hδ,?_⟩
  intro t r ht a hr b
  have neq : A H xs ms p t r ≠ 0 := by
    have k := u t r r ht (by grind) hr (by grind) hr (by grind)
    intro he
    rw [he] at k
    grind
  have key := cleared H xs nd ms sg hm p t r _ (sol t r ht (by grind) hr (by grind))
  refine ⟨neq,?_⟩
  rw [Field.div_eq_mul_inv,←key]
  have := Field.inv_mul_cancel neq
  grind

def LocalMin (M : Fn R) (t r : R) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ y : R, 0 ≤ y → r-ε < y → y < r+ε → M t r ≤ M t y

theorem transfer (M b q : Fn R) (t r δ : R) (hr : 0 < r) (hd : r < δ)
    (eq : ∀ y, 0 ≤ y → y < δ → M t y = b t y / q t y)
    (loc : LocalMin M t r) : Chain.Local b q t r := by
  obtain ⟨u,hu,h⟩ := loc
  obtain ⟨e,he,h1,h2⟩ := smaller hu (show 0 < δ-r by grind)
  refine ⟨e,he,?_⟩
  intro y hy yl yu
  rw [← eq r (by grind) hd,← eq y hy (by grind)]
  exact h y hy (by grind) (by grind)

/-- The critical objective differs from its value at zero arbitrarily
    close to zero on the positive side. -/
def Varies (M : Fn R) := ∀ δ : R, 0 < δ → ∃ r, 0 < r ∧ r < δ ∧ M 0 r ≠ M 0 0

theorem cross (b q M : Fn R) (nc : Varies M)
    (δ : R) (hδ : 0 < δ)
    (eq : ∀ r, 0 ≤ r → r < δ → q 0 r ≠ 0 ∧ M 0 r = b 0 r / q 0 r) :
    ∃ r, b 0 r*q 0 0 ≠ b 0 0*q 0 r := by
  obtain ⟨r,hr,h,ne⟩ := nc δ hδ
  obtain ⟨nz,e⟩ := eq 0 (by grind) hδ
  obtain ⟨nz',e'⟩ := eq r (by grind) h
  refine ⟨r,?_⟩
  intro bad
  apply ne
  rw [e,e',Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  have a := Field.inv_mul_cancel nz
  have b' := Field.inv_mul_cancel nz'
  calc
    _ = (b 0 r*q 0 0)*(q 0 0)⁻¹*(q 0 r)⁻¹ := by grind
    _ = _ := by rw [bad]; grind

/-- State-count bound for solutions of the first-step system itself.
    Assumptions: finite distinct states, a valid signed permutation list
    invariant under signed swaps, nonzero determinant at the origin,
    normalized start weights, bounded first difference quotients for
    entries, solved equations locally, and a nonconstant critical germ.
    No ratio or stationarity hypothesis on M is used. -/
theorem uniform (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : Signed xs ms) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0)
    (M : Fn R) (ρ : R) (hρ : 0 < ρ)
    (sol : ∀ t r, 0 ≤ t → t < ρ → 0 ≤ r → r < ρ → Solves H xs p t r (M t r))
    (nc : Varies M) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin M t r → 3 ≤ xs.length ∧ r^(xs.length-2) ≤ K*t := by
  obtain ⟨d,hd,e⟩ := ratio H hH xs nd ms sg hm p hp norm hD M ρ hρ sol
  have k := cross (B H xs ms p) (A H xs ms p) M nc d hd (e 0 · (by grind) hd)
  have a0 : A H xs ms p 0 0 = det H xs ms 0 0 := by unfold A; grind
  rw [a0] at k
  obtain ⟨u,K,hu,hK,h⟩ := Chain.uniform H hH xs nd ms hm p hp norm hD k
  obtain ⟨δ,hδ,h1,h2⟩ := smaller hd hu
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r ht a hr b loc
  apply h t r ht (by grind) hr (by grind)
  apply transfer M _ _ t r d hr (by grind) _ loc
  exact fun y hy yl => (e t y ht (by grind) hy yl).2

#print axioms cramer
#print axioms ratio
#print axioms uniform
end FirstStep
