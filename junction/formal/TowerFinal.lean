import TowerTransfer
import TowerSweep
/- Input tables use the signed factorial normalization of Moments.Ladder.
   TowerFactor converts to ordinary derivatives. TowerJet multiplies by
   successive affine factors at the level of these derivative tables.
   TowerShape and TowerTuran establish positivity and log concavity.

   With p and G the ordinary derivatives of the product and numerator,
   write E j = G (j+1) - p (j+1) / p j * G j. For j < d use the weight
   w = p j / p (j+1), otherwise use 1. TowerWeighted proves w > 0,
   w' >= 0 and (w E j)' = w E (j+1). TowerTransfer accounts for
   multiplicities in the initial root list using affine multiplication.
   TowerSweep restricts the cutoff to the last root at each step, applies
   Rolle, then propagates the factorial-scaled bounds back from that
   moving cutoff with the two comparison functions in TowerLink.
   No values at the origin enter the assumptions on F or H. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {i n : Nat} {t u B : R}
theorem signedBox (i : Nat) (e : -B≤t ∧ t≤B) : Box (fac i*B) (signFac i*t) := by
  have a := mul_le_mul_of_nonneg_left e.1 (le_of_lt (pos i))
  have b := mul_le_mul_of_nonneg_left e.2 (le_of_lt (pos i))
  unfold Box
  rcases signs (R:=R) i with z | z <;> rw [z] <;> grind

theorem unwrap (w : Box (fac (n+1)*B*u^n) (fac n*(-t))) :
    -(((n+1:Nat):R)*B*u^n)≤t ∧ t≤((n+1:Nat):R)*B*u^n := by
  unfold Box at w
  rw [fac] at w
  exact ⟨cancel (pos n) (by grind),cancel (pos n) (by grind)⟩

/-- Real-axis derivative tower. The later bound uses the same Rolle point x for all u and B. -/
theorem estimate (hc : Upper.CompleteUnit R) {F H : Nat → R → R} {b τ : Nat → R}
    {d k : Nat} {δ : R} (hp : 0<δ) (hb : ∀ i, i<d → 0<b i) (dk : d<k)
    (f : Moments.Ladder F k) (h : Moments.Ladder H k)
    (eq : ∀ x, 0<x → H 0 x=product b δ d x*F 0 x)
    (roots : Moments.Roots (Moments.Stationary F) k δ τ) :
    ∃ x:R, 0<x ∧ x≤δ ∧ H k x=0 ∧ ∀ u B:R, δ≤u → 0≤B →
      (∀ v, x≤v → v≤u → -B≤H k v ∧ H k v≤B) →
      -((k:R)*B*u^(k-1))≤product b δ d u*F 1 u ∧ product b δ d u*F 1 u≤ (k:R)*B*u^(k-1) := by
  cases k with
  | zero => omega
  | succ n =>
    have s := regular hp hb
    have r := rootTransfer s f h eq roots
    have l : Links (error (jet b δ d) (ordinary H)) n :=
      fun i q => weighted s (concave hp hb) (jetValid (n+1)) (valid h) (by omega)
    obtain ⟨x,p,a,z,j⟩ := sweep hc l r
    have endEq (v : R) : error (jet b δ d) (ordinary H) n v=signFac (n+1)*H (n+1) v :=
      stop s (by omega)
    rw [endEq] at z
    have t : H (n+1) x=0 := by
      apply inject (pos (n+1))
      rcases signs (R:=R) (n+1) with e|e <;> rw [e] at z <;> grind
    refine ⟨x,p,a,t,?_⟩
    intro u B q w m
    have y := j u (fac (n+1)*B) q (mul_nonneg (le_of_lt (pos (n+1))) w)
      (fun v i k => by rw [endEq];exact signedBox (n+1) (m v i k))
    rw [initial s (by omega) f h eq (lt_of_lt_of_le hp q)] at y
    exact unwrap y
#print axioms estimate
end Tower
