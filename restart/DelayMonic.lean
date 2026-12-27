import DelayBound
import Sharp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Degree Chain
namespace Delay
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem growth {n : Nat} {p : Fn R} (f : Fits n p) :
    ∃ C : R, 0 < C ∧ ∀ x, 1 ≤ x → x*p 0 x ≤ C*x^n := by
  obtain ⟨d,h⟩ := f
  induction h with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro x hx
    rw [Semiring.pow_zero]
    grind
  | @step n p dp a b hb h ih =>
    obtain ⟨C,hc,g⟩ := ih
    obtain ⟨A,ha,k⟩ := Bdd.const a
    have ub := (k 0 0 (by grind) zero_le_one (by grind) zero_le_one).2
    refine ⟨A+C,by grind,?_⟩
    intro x hx
    have xp : 0 < x := by grind
    have q : 1 ≤ x^n := by
      cases n with
      | zero => rw [Semiring.pow_zero]; grind
      | succ n => have := Sharp.powLarge hx (n+1) (by omega); grind
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ A by grind)
    have := mul_le_mul_of_nonneg_left (show a ≤ A*x^n by grind) (show 0 ≤ x by grind)
    have := mul_le_mul_of_nonneg_left (g x hx) (show 0 ≤ x by grind)
    rw [Semiring.pow_succ]
    grind

def zeroMat (R : Type) [Field R] : Mat R := fun _ _ _ => 0

/-- Strip the leading power off each product. -/
theorem pieceRemainder (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (m : Term R) :
    Fits xs.length (fun t r => piece H m xs t r -
      piece (zeroMat R) m xs 0 1 * r^xs.length) := by
  unfold piece
  induction xs with
  | nil =>
    apply (Fits.zero 0).eq
    intros; simp only [prod,List.length_nil,Semiring.pow_zero]; grind
  | cons i xs ih =>
    let v := entries H m.1
    have hv : ∀ j, Affine (v j) := fun j =>
      ⟨_, hH _ _, if m.1 j = j then 1 else 0,by intros; rfl⟩
    have p := (prod_bound v hv xs).scale (hH (m.1 i) i)
    apply (p.add (ih.affine (Good.const 0) (if m.1 i = i then 1 else 0))).eq
    intro t r
    simp only [prod,List.length_cons,Semiring.pow_succ,v,entries,zeroMat]
    grind

theorem detRemainder (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (ms : List (Term R)) :
    Fits xs.length (fun t r => det H xs ms t r - det (zeroMat R) xs ms 0 1 * r^xs.length) := by
  induction ms with
  | nil =>
    apply (Fits.zero _).eq
    intros; simp only [det,blend]; grind
  | cons i ms ih =>
    apply (((pieceRemainder H hH xs i).scale (Good.const i.2)).add ih).eq
    intros; simp only [det,blend]; grind

/-- The total signed weight on permutations fixing every state is one,
    i.e. the Leibniz expression evaluates to one on the identity matrix.
    The determinant is therefore monic, and rB = det - A has that same leading term. -/
theorem automatic (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0) (h : R → R) (hh : Good h)
    (pos : 0 < h 0) (unit : det (zeroMat R) xs ms 0 1 = 1) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      Local (paid h (B H xs ms p)) (A H xs ms p) t r →
      2 ≤ xs.length ∧ r^(xs.length-1) ≤ K*t := by
  apply delayBound H hH xs nd ms hm p hp norm hD h hh
  obtain ⟨bh,qh⟩ := degree H hH xs nd ms hm p hp norm
  have rem := detRemainder H hH xs ms
  rw [unit] at rem
  let c := B H xs ms p 0 0*(det H xs ms 0 0)⁻¹
  have F := ((qh.scale (Good.const (c+h 0))).center bh 1).center rem (h 0)
  obtain ⟨C,hc,g⟩ := growth F
  let x := 1+C*(h 0)⁻¹
  have xp := mul_pos hc (inv_pos_iff.mpr pos)
  have x1 : 1 ≤ x := by unfold x; grind
  have xe : C < x*h 0 := by
    have tx : x*h 0 = h 0+C := by
      unfold x
      calc
        _ = h 0 + C*((h 0)⁻¹*h 0) := by grind
        _ = _ := by rw [Field.inv_mul_cancel (show h 0 ≠ 0 by grind)]; grind
    rw [tx]; grind
  refine ⟨x,?_⟩
  intro bad
  have bad' : paid h (B H xs ms p) 0 x = c*A H xs ms p 0 x := by
    unfold c
    calc
      _ = (paid h (B H xs ms p) 0 x*det H xs ms 0 0)*(det H xs ms 0 0)⁻¹ := by
        rw [Semiring.mul_assoc,Field.mul_inv_cancel hD]; grind
      _ = _ := by rw [bad]; grind
  have pp : 0 < x^xs.length := by
    cases xs.length with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ n => have := Sharp.powLarge x1 (n+1) (by omega); grind
  have con := mul_lt_mul_of_pos_right xe pp
  have gg := g x x1
  have aux : (c+h 0)*A H xs ms p 0 x - 1*B H xs ms p 0 x -
      h 0*(det H xs ms 0 x-1*x^xs.length) = h 0*x^xs.length := by
    unfold paid A at bad'
    unfold A
    grind
  rw [aux] at gg
  grind
#print axioms automatic

/-- A local minimum for the delayed mean, from ordinary first-step equations
    for the active mean and positivity of the delay at criticality. -/
theorem firstStepBound (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (sg : FirstStep.Signed xs ms) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0) (h : R → R) (hh : Good h)
    (pos : 0 < h 0) (unit : det (zeroMat R) xs ms 0 1 = 1)
    (M : Fn R) (ρ : R) (hρ : 0 < ρ)
    (sol : ∀ t r, 0 ≤ t → t < ρ → 0 ≤ r → r < ρ → FirstStep.Solves H xs p t r (M t r)) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      FirstStep.LocalMin (paid h M) t r → 2 ≤ xs.length ∧ r^(xs.length-1) ≤ K*t := by
  obtain ⟨d,hd,e⟩ := FirstStep.ratio H hH xs nd ms sg hm p hp norm hD M ρ hρ sol
  obtain ⟨u,K,hu,hK,b⟩ := automatic H hH xs nd ms hm p hp norm hD h hh pos unit
  obtain ⟨δ,hδ,h1,h2⟩ := smaller hd hu
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r ht z hr v loc
  apply b t r ht (by grind) hr (by grind)
  apply FirstStep.transfer (paid h M) _ _ t r d hr (by grind) _ loc
  intro y hy yl
  unfold paid
  rw [(e t y ht (by grind) hy yl).2, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind
#print axioms firstStepBound
end Delay
