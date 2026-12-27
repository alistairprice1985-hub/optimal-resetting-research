import TowerTuran
import TowerLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {P H : Nat → R → R} {d k i : Nat} {x : R}
def error (P H : Nat → R → R) (i : Nat) (x : R) :=
  H (i+1) x-P (i+1) x*(P i x)⁻¹*H i x

theorem stop (s : Shape P d) (e : d≤i) : error P H i x=H (i+1) x := by
  rw [error,s.stop (i+1) (by omega)];grind

theorem ratioUp {a b c : R} (p : 0<b) (q : a*c≤b*b) :
    0≤b*b⁻¹+a*(-c*(b⁻¹)^2) := by
  have t := mul_le_mul_of_nonneg_right q (le_of_lt (mul_pos (ip p) (ip p)))
  have j : b*b*(b⁻¹*b⁻¹)=1 := by
    rw [show b*b*(b⁻¹*b⁻¹)=(b*b⁻¹)^2 by grind,Field.mul_inv_cancel (by grind)];grind
  rw [Field.mul_inv_cancel (by grind)]
  grind

theorem weighted (s : Shape P d) (c : Turan P) (f : Valid P k) (g : Valid H k)
    (t : i+1<k) : Nonempty (Link (error P H i) (error P H (i+1))) := by
  by_cases e : d≤i
  · refine ⟨⟨_,_,_,_,Der.const 1,g (i+1) t,fun _ _ => zero_lt_one,
      fun _ _ => le_refl _,?_,?_⟩⟩
    · intro x _;rw [stop s e];grind
    intro x _;rw [stop s (by omega : d≤i+1)];grind
  have l : i+1≤d := by omega
  have h := (f i (by omega)).mul (reciprocal (f (i+1) t)
    (fun x q => ⟨s.posAt l q,s.lower _ _ q⟩))
  refine ⟨⟨_,_,_,_,h,(h.mul (g (i+1) t)).sub (g i (by omega)),?_,?_,?_,?_⟩⟩
  · intro x p
    exact mul_pos (s.posAt (by omega) (le_of_lt p)) (ip (s.posAt l (le_of_lt p)))
  · intro x p
    exact ratioUp (s.posAt l (le_of_lt p)) (c i x p)
  · intro x p
    have a := Field.mul_inv_cancel (a:=P i x) (by have := s.posAt (i:=i) (by omega) (le_of_lt p);grind)
    have b := Field.mul_inv_cancel (a:=P (i+1) x) (by have := s.posAt l (le_of_lt p);grind)
    have j : P i x*(P (i+1) x)⁻¹*(P (i+1) x*(P i x)⁻¹)=1 := by
      rw [show P i x*(P (i+1) x)⁻¹*(P (i+1) x*(P i x)⁻¹)=
        (P i x*(P i x)⁻¹)*(P (i+1) x*(P (i+1) x)⁻¹) by grind,a,b];grind
    rw [error]
    grind
  intro x p
  have b := Field.mul_inv_cancel (a:=P (i+1) x) (by have := s.posAt l (le_of_lt p);grind)
  rw [error,b]
  grind
#print axioms weighted
end Tower
