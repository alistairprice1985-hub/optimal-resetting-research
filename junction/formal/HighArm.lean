import HighLog
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

variable {u v w : Nat → R}

def Sum (u : Nat → R) (a : R) :=
  (∀ n, Moments.partialSum u n ≤ a) ∧
  ∀ c, (∀ n, Moments.partialSum u n ≤ c) → a ≤ c

theorem Sum.approx (h : Sum u a) (p : ∀ i, 0 ≤ u i) (d : 0 < t) :
    ∃ m, ∀ n, m ≤ n → a-t ≤ Moments.partialSum u n := by
  have q : ∃ m, a-t ≤ Moments.partialSum u m := by
    by_cases e : ∃ m, a-t ≤ Moments.partialSum u m
    · exact e
    have := h.2 (a-t) (fun i => by
      have k : ¬(a-t ≤ Moments.partialSum u i) := fun l => e ⟨i,l⟩
      grind)
    grind
  obtain ⟨m,h⟩ := q
  refine ⟨m,fun n l => le_trans h (monot ?_ l)⟩
  intro i; rw [Moments.partialSum]; have := p i; grind

theorem scalarError (h : a-t ≤ b) (q : b ≤ a) (x : R) :
    x*b ≤ x*a + (1+x^2)*t := by
  have l := sq_nonneg (a:=x+1)
  have y := sq_nonneg (a:=x)
  have p := mul_le_mul_of_nonneg_right (show -x ≤ 1+x^2 by grind)
    (show 0 ≤ a-b by grind)
  have z := mul_le_mul_of_nonneg_left (show a-b ≤ t by grind) (show 0 ≤ 1+x^2 by grind)
  grind

theorem transferSum (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (f : Sum u r) (g : Sum v s) (j : Sum w t)
    (h : ∀ i, 0 ≤ a*u i+b*v i+c*w i) : 0 ≤ a*r+b*s+c*t := by
  by_cases z : a*r+b*s+c*t < 0
  · let M := 3+a^2+b^2+c^2
    have p : 0 < 2*M := by
      have := sq_nonneg (a:=a); have := sq_nonneg (a:=b); have := sq_nonneg (a:=c)
      unfold M; grind
    let e := -(a*r+b*s+c*t)*(2*M)⁻¹
    have y : 0 < e := mul_pos (by grind) (inv_pos_iff.mpr p)
    have eq : 2*M*e = -(a*r+b*s+c*t) := by
      have := Field.inv_mul_cancel (a:=2*M) (by grind)
      unfold e; grind
    obtain ⟨m,x⟩ := f.approx hu y
    obtain ⟨n,l⟩ := g.approx hv y
    obtain ⟨k,o⟩ := j.approx hw y
    have q : ∀ N, 0 ≤ a*Moments.partialSum u N + b*Moments.partialSum v N +
        c*Moments.partialSum w N := by
      intro N
      induction N with
      | zero => simp only [Moments.partialSum]; grind
      | succ N ih =>
        have := h N
        simp only [Moments.partialSum]
        grind
    let N := m+n+k
    have := q N
    have := scalarError (x N (by unfold N; omega)) (f.1 N) a
    have := scalarError (l N (by unfold N; omega)) (g.1 N) b
    have := scalarError (o N (by unfold N; omega)) (j.1 N) c
    unfold M at eq; grind
  grind

/-- μ i is a positive pole distance, w i is this mode's contribution
    to ρ(r). Derivative moments are normalized by j!. -/
structure Mixture (r : R) (μ w : Nat → R) (x : Jet R) : Prop where
  pole : ∀ i, 0 < μ i
  mass : ∀ i, 0 ≤ w i
  val : Sum w x.v
  neg : Sum (fun i => w i*(μ i+r)⁻¹) (-x.d)
  sec : ∃ y, x.dd = 2*y ∧ Sum (fun i => w i*((μ i+r)⁻¹)^2) y

theorem Mixture.spectral (h : Mixture r u w x) (hr : 0 < r) : Spectral r x := by
  intro a b c q
  obtain ⟨y,ey,sy⟩ := h.sec
  have p : ∀ i, 0 ≤ (u i+r)⁻¹ := by
    intro i
    have := inv_pos_iff.mpr (show 0 < u i+r by have := h.pole i; grind)
    grind
  have j := transferSum (a:=a) (b:=b) (c:=c) h.mass
    (fun i => mul_nonneg (h.mass i) (p i))
    (fun i => mul_nonneg (h.mass i) sq_nonneg) h.val h.neg sy
  have t : 0 ≤ a*x.v+b*(-x.d)+c*y := by
    apply j
    intro i
    have d := h.pole i
    have inv := Field.inv_mul_cancel (a:=u i+r) (by grind)
    have := mul_nonneg (show 0 ≤ u i by grind) (p i)
    have := mul_nonneg (h.mass i) (q _ (p i) (by grind))
    grind
  rw [ey]; grind

#print axioms Mixture.spectral

end High
