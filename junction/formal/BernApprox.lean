import BernSmooth
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}


/-- Uniform squared primitive error, with the binomial factor 1/4. -/
theorem squared (p : Segment w X K) (n : Nat) (l : Inside X x) :
    4*((n+1:Nat):R)*(I w x-I (smooth n X w) x)^2 ≤ (K*X)^2 := by
  have a := unit p.len l
  have u : K*mesh n X*((n+1:Nat):R)*(X⁻¹*x)=K*x := by
    rw [Semiring.mul_assoc K,mesh_eq, Semiring.mul_assoc K,←Semiring.mul_assoc X,
      Field.mul_inv_cancel (by have := p.len; grind)]
    grind
  have v := error (f:=data n X w) (c:=I w x) a.1 a.2 (by
    intro i hi
    have h := lipSq p (point_range p.len hi) l
    unfold data
    rw [show K*mesh n X*(i:R) = K*point n X i by unfold point; grind]
    exact h) u
  have r := mul_le_mul_of_nonneg_left v (le_of_lt (cast_pos n))
  have g : ((n+1:Nat):R)*(((n+1:Nat):R)*(K*mesh n X)^2) = (K*X)^2 := by
    rw [show ((n+1:Nat):R)*(((n+1:Nat):R)*(K*mesh n X)^2) =
      (K*(mesh n X*((n+1:Nat):R)))^2 by grind,mesh_eq]
  rw [g] at r
  rw [primitive p n l]
  grind

def Enough (n : Nat) (X K h : R) := (K*X)^2 ≤ 4*((n+1:Nat):R)*h^2

theorem degree (hc : CompleteUnit R) (hx : 0<X) (hk : 0<K) (hh : 0<h) :
    ∃ n : Nat, Enough n X K h ∧ 4*(n:R)*h^2 ≤ (K*X)^2 := by
  have a : 0<4*h^2 := mul_pos (by grind) (power_pos hh 2)
  obtain ⟨n,u,r⟩ := DiskProof.stepCount hc a (power_pos (mul_pos hk hx) 2)
  cases n with
  | zero =>
    rw [Semiring.natCast_zero] at u
    have := power_pos (mul_pos hk hx) 2
    grind
  | succ n =>
    refine ⟨n,?_⟩
    unfold Enough
    rw [Semiring.natCast_succ] at u r ⊢
    grind

theorem close (p : Segment w X K) (hh : 0<h) (q : Enough n X K h) (l : Inside X x) :
    -h≤I w x-I (smooth n X w) x ∧ I w x-I (smooth n X w) x≤h := by
  have a := squared p n l
  unfold Enough at q
  have s : 0<4*((n+1:Nat):R) := mul_pos (by grind) (cast_pos n)
  have d : (I w x-I (smooth n X w) x)^2 ≤ h^2 := by
    apply Classical.byContradiction
    intro u
    have := mul_lt_mul_of_pos_left (show h^2 < (I w x-I (smooth n X w) x)^2 by grind) s
    grind
  generalize I w x-I (smooth n X w) x=z at d ⊢
  constructor
  · apply Classical.byContradiction
    intro u
    have := mul_pos (show 0< -z-h by grind) (show 0< -z+h by grind)
    grind
  apply Classical.byContradiction
  intro u
  have := mul_pos (show 0<z-h by grind) (show 0<z+h by grind)
  grind

/-- One universal choice of degree for all speeds on the specified segment. -/
theorem choose (hc : CompleteUnit R) (hx : 0<X) (hk : 0<K) (hh : 0<h) :
    ∃ n : Nat, ∀ w, Segment w X K →
      Segment (smooth n X w) X K ∧ Polynomial (smooth n X w) ∧
      I (smooth n X w) X=I w X ∧ ∀ x, Inside X x →
      -h≤I w x-I (smooth n X w) x ∧ I w x-I (smooth n X w) x≤h := by
  obtain ⟨n,q,_⟩ := degree hc hx hk hh
  exact ⟨n,fun w p => ⟨segment p n,smooth_poly n X w,total p n,fun _ l => close p hh q l⟩⟩

#print axioms choose
end Bern

