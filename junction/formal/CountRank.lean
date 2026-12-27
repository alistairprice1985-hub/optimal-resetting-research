import Count
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

abbrev Vec (R : Type) := Nat → R

def Support (x : Vec R) (n : Nat) := ∀ i, n ≤ i → x i = 0

def Linear (f : Vec R → R) :=
  ∀ x y : Vec R, ∀ a b : R, f (fun i => a*x i+b*y i) = a*f x+b*f y

def skip (n p : Nat) (x : Vec R) : Vec R :=
  fun i => if i=p then 0 else if i=n then x p else x i

theorem skip_add (n p : Nat) (x y : Vec R) (a b : R) :
    skip n p (fun i => a*x i+b*y i) =
    (fun i => a*skip n p x i+b*skip n p y i) := by
  funext i; unfold skip; split <;> grind

/-- Projection along a vector whose first evaluation is nonzero. -/
def project (n p : Nat) (v : Vec R) (f : Vec R → R) (x : Vec R) : Vec R :=
  fun i => skip n p x i - (f (skip n p x) / f v)*v i

theorem project_add {f : Vec R → R} (h : Linear f) (n p : Nat)
    (v x y : Vec R) (a b : R) :
    project n p v f (fun i => a*x i+b*y i) =
    (fun i => a*project n p v f x i+b*project n p v f y i) := by
  funext i
  unfold project
  rw [skip_add,h]
  simp only [Field.div_eq_mul_inv]; grind

theorem project_first {f : Vec R → R} (h : Linear f) {v : Vec R}
    (e : f v ≠ 0) (n p : Nat) (x : Vec R) : f (project n p v f x) = 0 := by
  have eq : project n p v f x =
      (fun i => 1*skip n p x i+(-(f (skip n p x) / f v))*v i) := by
    funext; unfold project; grind
  rw [eq,h,Field.div_eq_mul_inv]
  have := Field.inv_mul_cancel e
  grind

theorem project_ne {f : Vec R → R} {v : Vec R}
    (nz : v p ≠ 0) {x : Vec R}
    (sx : Support x n) (nx : ∃ i, x i ≠ 0) :
    ∃ i, project n p v f x i ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  have z : ∀ i, project n p v f x i = 0 := fun i => Classical.byContradiction
    (fun e => bad ⟨i,e⟩)
  have w := z p
  unfold project at w
  have r : skip n p x p = 0 := by simp [skip]
  rw [r] at w
  have k : f (skip n p x) / f v = 0 := by
    have := Field.inv_mul_cancel nz
    grind
  obtain ⟨i,hi⟩ := nx
  have l : i < n := by
    by_cases b : n ≤ i
    · exact False.elim (hi (sx i b))
    omega
  by_cases e : i=p
  · subst i
    have u := z n
    unfold project at u
    rw [k] at u
    have : skip n p x n = x p := by simp [skip,show n ≠ p by omega]
    grind
  have u := z i
  unfold project at u
  rw [k] at u
  have : skip n p x i = x i := by simp [skip,e,show i ≠ n by omega]
  grind

/-- If there are more spectral coefficients than evaluation constraints,
    a nonzero linear combination vanishes at every evaluation point. -/
theorem kernel (f : Nat → Vec R → R) (lin : ∀ i, i < k → Linear (f i)) (lt : k < n) :
    ∃ x, Support x n ∧ (∃ i, x i ≠ 0) ∧ ∀ i, i < k → f i x = 0 := by
  induction k generalizing f n with
  | zero =>
    refine ⟨fun i => if i=0 then 1 else 0,?_,⟨0,by simp; grind⟩,by intros; omega⟩
    intro i hi; simp [show i ≠ 0 by omega]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have l := lin k (by omega)
      by_cases vanish : ∀ x, Support x (n+1) → f k x = 0
      · obtain ⟨x,s,h,z⟩ := ih f (n:=n+1) (fun i hi => lin i (by omega)) (by omega)
        refine ⟨x,s,h,?_⟩
        intro j hj
        by_cases e : j=k
        · rw [e]; exact vanish x s
        exact z j (by omega)
      obtain ⟨v,sv,hv⟩ : ∃ v, Support v (n+1) ∧ f k v ≠ 0 := by
        apply Classical.byContradiction
        intro bad
        exact vanish (fun x s => Classical.byContradiction (fun e => bad ⟨x,s,e⟩))
      obtain ⟨p,ne⟩ : ∃ p, v p ≠ 0 := by
        apply Classical.byContradiction
        intro bad
        have zv : (fun i => 0*v i+0*v i) = v := by
          funext i
          have : v i = 0 := Classical.byContradiction (fun e => bad ⟨i,e⟩)
          grind
        have t := l v v 0 0
        rw [zv] at t
        grind
      have hp : p < n+1 := by
        by_cases e : n+1 ≤ p
        · exact False.elim (ne (sv p e))
        omega
      let g := fun i x => f i (project n p v (f k) x)
      have lg : ∀ i, i < k → Linear (g i) := by
        intro i hi x y a b
        unfold g
        rw [project_add l,lin i (by omega)]
      obtain ⟨x,s,h,z⟩ := ih g (n:=n) lg (by omega)
      refine ⟨project n p v (f k) x,?_,project_ne ne s h,?_⟩
      · intro i hi
        have e : skip n p x i = 0 := by
          simp [skip,show i ≠ p by omega,show i ≠ n by omega,s i (by omega)]
        unfold project
        rw [sv i hi,e]; grind
      · intro i hi
        by_cases e : i=k
        · rw [e]; exact project_first l hv n p x
        exact z i (by omega)
#print axioms kernel

end Count
