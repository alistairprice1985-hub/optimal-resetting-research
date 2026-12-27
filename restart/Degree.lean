import Upper
/- Degree reduction for finite signed Leibniz sums, with no hypothesis on
   eigenvalues, signs, or the choice of permutation enumeration. -/
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Degree
open Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Good (c : R → R) : Prop :=
  ∃ a : R, ∃ b : R → R, Bdd (fun t _ => b t) ∧ ∀ t, c t = a + t*b t

def Fits (n : Nat) (f : Fn R) : Prop := ∃ d, Poly n f d

variable {c e : R → R} {n : Nat} {f g : Fn R}

theorem Good.const (a : R) : Good (fun _ => a) :=
  ⟨a,_,Bdd.const 0,by intros; grind⟩

theorem Good.mul (hc : Good c) (he : Good e) : Good (fun t => c t * e t) := by
  obtain ⟨a,b,hb,h⟩ := hc
  obtain ⟨x,y,hy,j⟩ := he
  refine ⟨a*x,fun t => b t*(x+t*y t)+a*y t,
    (hb.mul ((Bdd.const x).add (Bdd.time.mul hy))).add ((Bdd.const a).mul hy),?_⟩
  intro t
  dsimp only
  rw [h,j]
  grind

theorem Fits.eq (hf : Fits n f) (h : ∀ t r, f t r = g t r) : Fits n g :=
  (show f = g from funext fun t => funext (h t)) ▸ hf

theorem Fits.zero (n : Nat) : Fits n (fun (_ _ : R) => 0) := by
  induction n with
  | zero => exact ⟨_,Poly.zero⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := ih
    apply Fits.eq ⟨_, Poly.step 0 _ (Bdd.const 0) h⟩
    intros; grind

theorem Fits.add (hf : Fits n f) (hg : Fits n g) : Fits n (fun t r => f t r + g t r) := by
  obtain ⟨_,h⟩ := hf
  induction h generalizing g with
  | zero =>
    apply hg.eq
    intros; grind
  | step a b hb _ ih =>
    obtain ⟨_,j⟩ := hg
    cases j with
    | step x y hy prev =>
      obtain ⟨_,s⟩ := ih ⟨_,prev⟩
      apply Fits.eq ⟨_,Poly.step (a+x) (fun t => b t+y t) (hb.add hy) s⟩
      intros; grind

theorem Fits.scale (hf : Fits n f) (hc : Good c) : Fits n (fun t r => c t*f t r) := by
  obtain ⟨_,h⟩ := hf
  induction h with
  | zero =>
    apply (Fits.zero 0).eq
    intros; grind
  | step a b hb _ ih =>
    obtain ⟨_,s⟩ := ih
    obtain ⟨u,v,hv,h⟩ := hc.mul (show Good (fun t => a+t*b t) from ⟨a,b,hb,fun _ => rfl⟩)
    apply Fits.eq ⟨_,Poly.step u v hv s⟩
    intro t r
    have := h t
    grind

theorem Fits.pad (hf : Fits n f) : Fits (n+1) f := by
  obtain ⟨_,h⟩ := hf
  induction h with
  | zero => exact Fits.zero _
  | step a b hb _ ih =>
    obtain ⟨_,s⟩ := ih
    exact ⟨_,Poly.step a b hb s⟩

theorem Fits.affine (hf : Fits n f) (hc : Good c) (a : R) :
    Fits (n+1) (fun t r => (c t + r*a)*f t r) := by
  obtain ⟨_,h⟩ := hf.scale (Good.const a)
  apply ((hf.pad.scale hc).add (show Fits (n+1) _ from
    ⟨_,Poly.step 0 _ (Bdd.const 0) h⟩)).eq
  intros; grind

theorem Fits.center (hf : Fits n f) (hg : Fits n g) (a : R) :
    Fits n (fun t r => f t r - a*g t r) := by
  apply (hf.add (hg.scale (Good.const (-a)))).eq
  intros; grind

def prod (v : Nat → Fn R) : List Nat → Fn R
  | [] => fun _ _ => 1
  | i :: xs => fun t r => v i t r * prod v xs t r

def Affine (v : Fn R) := ∃ c : R → R, Good c ∧ ∃ a : R, ∀ t r, v t r = c t+r*a

theorem prod_bound (v : Nat → Fn R) (hv : ∀ j, Affine (v j)) (xs : List Nat) :
    Fits (xs.length+1) (prod v xs) := by
  induction xs with
  | nil =>
    apply Fits.eq ⟨_,Poly.step 1 _ (Bdd.const 0) Poly.zero⟩
    intros; simp only [prod]; grind
  | cons i xs ih =>
    obtain ⟨c,hc,a,h⟩ := hv i
    apply (ih.affine hc a).eq
    intros; simp only [prod,h]

theorem prod_drop (v : Nat → Fn R) (hv : ∀ j, Affine (v j))
    (xs : List Nat) (i : Nat) (hi : i ∈ xs)
    (flat : ∃ c : R → R, Good c ∧ ∀ t r, v i t r = c t) :
    Fits xs.length (prod v xs) := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with e|hi
    · subst j
      obtain ⟨c,hc,h⟩ := flat
      apply ((prod_bound v hv xs).scale hc).eq
      intros; simp only [prod,h]
    · obtain ⟨c,hc,a,h⟩ := hv j
      apply ((ih hi).affine hc a).eq
      intros; simp only [prod,h]

def replace (v : Nat → Fn R) (i : Nat) (u : Fn R) : Nat → Fn R :=
  fun j => if j = i then u else v j

theorem prod_off (v : Nat → Fn R) (i : Nat) (xs : List Nat) (hi : i ∉ xs)
    (u : Fn R) (t r : R) : prod (replace v i u) xs t r = prod v xs t r := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have ne : j ≠ i := by intro e; subst j; simp at hi
    have no : i ∉ xs := fun h => hi (List.mem_cons.mpr (.inr h))
    simp only [prod, ih no, replace, if_neg ne]

theorem prod_diff (v : Nat → Fn R) (i : Nat) (xs : List Nat)
    (nd : xs.Nodup) (hi : i ∈ xs) (t r : R) :
    prod (replace v i (fun t r => v i t r - r)) xs t r =
    prod v xs t r - r * prod (replace v i (fun _ _ => 1)) xs t r := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with e|hi
    · subst j
      simp only [prod, prod_off v i xs no, replace, if_true]
      grind
    · have ne : j ≠ i := by intro e; subst j; contradiction
      simp only [prod, ih nd hi, replace, if_neg ne]
      grind

abbrev Mat (R : Type) := Nat → Nat → R → R
abbrev Term (R : Type) := (Nat → Nat) × R

def entries (H : Mat R) (σ : Nat → Nat) : Nat → Fn R :=
  fun j t r => H (σ j) j t + r*(if σ j = j then 1 else 0)

def valid (xs : List Nat) (σ : Nat → Nat) : Prop :=
  (∀ j, j ∈ xs → σ j ∈ xs) ∧
  ∀ j k, j ∈ xs → k ∈ xs → σ j = σ k → j = k

def piece (H : Mat R) (m : Term R) (xs : List Nat) := prod (entries H m.1) xs
def subpiece (H : Mat R) (m : Term R) (xs : List Nat) (i : Nat) :=
  prod (replace (entries H m.1) i (fun _ _ => 1)) xs

theorem term_bounds (H : Mat R) (hH : ∀ j k, Good (H j k))
    (m : Term R) (xs : List Nat) (nd : xs.Nodup) (hm : valid xs m.1)
    (i : Nat) (hi : i ∈ xs) :
    Fits xs.length (subpiece H m xs i) ∧
    Fits xs.length (fun t r => piece H m xs t r - r*subpiece H m xs i t r) := by
  let v := entries H m.1
  have hv : ∀ j, Affine (v j) := fun j => ⟨_, hH _ _, if m.1 j = j then 1 else 0,by intros; rfl⟩
  constructor
  · apply prod_drop _ _ xs i hi
    · exact ⟨_,Good.const 1, by intros; simp [replace]⟩
    · intro j
      by_cases h : j = i
      · simp only [replace,h,if_true]
        exact ⟨_,Good.const 1,0,by intros; grind⟩
      · simp only [replace,if_neg h]
        exact hv j
  · let w := replace v i (fun t r => v i t r - r)
    have hw : ∀ j, Affine (w j) := by
      intro j
      by_cases h : j = i
      · subst j
        obtain ⟨c,hc,a,e⟩ := hv i
        exact ⟨c,hc,a-1,by intros; simp only [w,replace,if_true,e]; grind⟩
      · simp only [w,replace,if_neg h]
        exact hv j
    apply Fits.eq (f := prod w xs) _ (prod_diff v i xs nd hi)
    by_cases h : m.1 i = i
    · apply prod_drop w hw xs i hi
      exact ⟨_,hH i i,by intros; simp only [w,replace,if_true,v,entries,h]; grind⟩
    · have hj := hm.1 i hi
      have ne : m.1 (m.1 i) ≠ m.1 i := fun e => h (hm.2 _ _ hj hi e)
      apply prod_drop w hw xs _ hj
      exact ⟨_,hH (m.1 (m.1 i)) (m.1 i),
        by intros; simp only [w,replace,if_neg h,v,entries,if_neg ne]; grind⟩

variable {I : Type}

def blend (w : I → R → R) (G : I → Fn R) : List I → Fn R
  | [] => fun _ _ => 0
  | j :: xs => fun t r => w j t * G j t r + blend w G xs t r

theorem blend_bound (w : I → R → R) (hw : ∀ j, Good (w j))
    (G : I → Fn R) (xs : List I) (hG : ∀ i ∈ xs, Fits n (G i)) :
    Fits n (blend w G xs) := by
  induction xs with
  | nil => exact Fits.zero _
  | cons i xs ih =>
    exact ((hG i (by simp)).scale (hw i)).add
      (ih (fun j hj => hG j (List.mem_cons.mpr (.inr hj))))

theorem blend_diff (w : I → R → R) (G J : I → Fn R) (xs : List I) (t r : R) :
    blend w (fun i t r => G i t r-r*J i t r) xs t r =
    blend w G xs t r - r*blend w J xs t r := by
  induction xs with
  | nil => simp only [blend]; grind
  | cons i xs ih => simp only [blend,ih]; grind

theorem blend_fixed (w : I → R → R) (xs : List I) (f : Fn R) (t r : R) :
    blend w (fun _ => f) xs t r =
    blend w (fun _ _ _ => 1) xs t 0 * f t r := by
  induction xs with
  | nil => simp only [blend]; grind
  | cons i xs ih => simp only [blend,ih]; grind

/-- H is minus the transient subgenerator. Use the usual signed list of
    permutations for ms. The conclusions hold for any finite list of
    permutations with arbitrary fixed scalar coefficients. -/
def det (H : Mat R) (xs : List Nat) (ms : List (Term R)) :=
  blend (fun m _ => m.2) (fun m => piece H m xs) ms

def column (H : Mat R) (xs : List Nat) (ms : List (Term R)) (i : Nat) :=
  blend (fun m _ => m.2) (fun m => subpiece H m xs i) ms

def B (H : Mat R) (xs : List Nat) (ms : List (Term R)) (p : Nat → R → R) :=
  blend p (column H xs ms) xs

def A (H : Mat R) (xs : List Nat) (ms : List (Term R)) (p : Nat → R → R) : Fn R :=
  fun t r => det H xs ms t r - r*B H xs ms p t r

def normalized (p : Nat → R → R) (xs : List Nat) : Prop :=
  ∀ t, blend p (fun _ _ _ => 1) xs t 0 = 1

theorem degree (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs) :
    Fits xs.length (B H xs ms p) ∧ Fits xs.length (A H xs ms p) := by
  constructor
  · apply blend_bound p hp
    intro i hi
    apply blend_bound _ (fun _ => Good.const _)
    intro m h
    exact (term_bounds H hH m xs nd (hm m h) i hi).1
  · let G : Nat → Fn R := fun _ => det H xs ms
    let J := column H xs ms
    apply Fits.eq (f := blend p (fun i t r => G i t r-r*J i t r) xs)
    · apply blend_bound p hp
      intro i hi
      apply Fits.eq (f := blend (fun m : Term R => fun _ => m.2)
        (fun m t r => piece H m xs t r-r*subpiece H m xs i t r) ms)
      · apply blend_bound _ (fun _ => Good.const _)
        intro m h
        exact (term_bounds H hH m xs nd (hm m h) i hi).2
      · exact blend_diff _ (fun m => piece H m xs) (fun m => subpiece H m xs i) ms
    · intro t r
      rw [blend_diff, blend_fixed p xs (det H xs ms),norm t]
      dsimp only [A, B, J]
      grind

theorem centered (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0) :
    let q := A H xs ms p
    let b := B H xs ms p
    let c := b 0 0 * (q 0 0)⁻¹
    let f := fun t r => b t r - c*q t r
    Fits xs.length f ∧ Fits xs.length q ∧ f 0 0 = 0 ∧ q 0 0 ≠ 0 := by
  obtain ⟨hb,ha⟩ := degree H hH xs nd ms hm p hp norm
  have ne : A H xs ms p 0 0 ≠ 0 := by unfold A; grind
  have e := Field.inv_mul_cancel ne
  exact ⟨hb.center ha _,ha,by grind,ne⟩

#print axioms degree
#print axioms centered
end Degree
