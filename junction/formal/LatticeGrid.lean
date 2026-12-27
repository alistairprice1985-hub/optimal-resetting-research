import LatticeReady
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

variable {E : R → R}
open Switch.BM

variable {κ : R}

theorem gridWidth (hc : CompleteUnit R) (u : 0<d) (v : 0<s) (w : 0<l) :
    ∃ j : Nat, 0<j ∧ ∀ k : Nat, j≤k → ∃ h a, 0<h ∧ h≤l ∧ (k:R)*(h*d)=s ∧ (1+h)*a=1-h := by
  obtain ⟨j,t,_⟩ := stepCount hc (mul_pos u w) v
  have z : 0<j := by
    by_cases y : j=0
    · rw [y,Semiring.natCast_zero] at t;grind
    omega
  refine ⟨j,z,?_⟩
  intro k i
  have r : (j:R)≤(k:R) := by
    obtain ⟨a,b⟩ := Nat.exists_eq_add_of_le i
    rw [b,Semiring.natCast_add];have := cast_nn (R:=R) a;grind
  have p : 0<(k:R)*d := by
    have o : 0<(j:R) := by
      cases j with
      | zero => omega
      | succ j => rw [Semiring.natCast_succ];have := cast_nn (R:=R) j;grind
    exact mul_pos (by grind) u
  let h := s*((k:R)*d)⁻¹
  have a := mul_pos v (inv_pos_iff.mpr p)
  have b : (k:R)*(h*d)=s := by
    have := congrArg (fun x => s*x) (Field.mul_inv_cancel (show (k:R)*d≠0 by grind))
    unfold h;grind
  refine ⟨h,(1-h)*(1+h)⁻¹,a,?_,b,?_⟩
  · apply (mul_le_mul_iff_of_pos_left p).mp
    have := mul_le_mul_of_nonneg_right r (le_of_lt (mul_pos u w))
    grind
  have := congrArg (fun x => (1-h)*x) (Field.mul_inv_cancel (show 1+h≠0 by unfold h;grind))
  grind

/-- Every sufficiently fine equal-cell subdivision of any prescribed total optical
    distance admits a common synthesis threshold for all coefficient vectors. -/
theorem onGrid (hc : CompleteUnit R) (e : Exponential E) (m : Nat) (i : 0<n)
    (g : 0<γ) (u : 0<d) (y : 0<κ) (j : κ≤1) (l : 1≤L) (t : 0<ε) (o : 0<s) :
    ∃ k₀ : Nat, 0<k₀ ∧ ∀ k : Nat, k₀≤k → ∃ h a J, (k:R)*(h*d)=s ∧
      ∀ N,J≤N → Ready E a h d κ L γ ε m n N := by
  obtain ⟨b,w,p⟩ := enough hc e m i g u y j l t
  obtain ⟨r,q,f⟩ := gridWidth hc u o w
  refine ⟨r,q,?_⟩
  intro k t
  obtain ⟨h,a,x,l,s,w⟩ := f k t
  obtain ⟨J,g⟩ := p h x l a w
  exact ⟨h,a,J,s,g⟩
#print axioms onGrid
end Optical.Lattice
