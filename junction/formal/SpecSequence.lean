import SpecState
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
open Spec
variable (p : Segment w L K)
noncomputable def mode (n : Nat) := (select (stage p n)).E
noncomputable def tau (n : Nat) := (select (stage p n)).s
noncomputable def poles (n : Nat) := K*(p.tau n)⁻¹
noncomputable def weight (n : Nat) := (p.A one (p.mode n))^2*(p.tau n)⁻¹
noncomputable def rem (n : Nat) := (stage p n).rest
theorem modeEigen (n : Nat) : p.Eigen (p.tau n) (p.mode n) :=
  (select (stage p n)).eigen
theorem modeNorm (n : Nat) : p.A (p.mode n) (p.mode n)=1 :=
  (select (stage p n)).unit
theorem modeEnergy (n : Nat) : p.B (p.mode n) (p.mode n)=p.tau n := by
  rw [(p.modeEigen n).test,p.modeNorm,Semiring.mul_one]
theorem tauBest (n : Nat) : p.Rayleigh (stage p n).prev (p.tau n) :=
  (select (stage p n)).best
theorem tauPos (n : Nat) : 0<p.tau n := (p.tauBest n).pos
theorem polesPos (n : Nat) : 0<p.poles n := mul_pos p.bound (inv_pos_iff.mpr (p.tauPos n))
theorem weightNN (n : Nat) : 0≤p.weight n :=
  mul_nonneg sq_nonneg (le_of_lt (inv_pos_iff.mpr (p.tauPos n)))
theorem poleTau (n : Nat) : p.poles n*p.tau n=K := by
  unfold poles
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by have := p.tauPos n; grind),Semiring.mul_one]

theorem remZ : p.rem 0=one := rfl
theorem remS (n : Nat) :
    p.rem (n+1)=Spec.add (p.rem n) (-(p.A one (p.mode n))) (p.mode n) := rfl
theorem remNorm (n : Nat) : (p.A (p.rem n) (p.rem n))^2 ≤ 4*K*p.tau n :=
  p.multResidual (stage p n).nonzero (stage p n).projection
    ((p.tauBest n).bound _ (stage p n).perp)

variable {n i j : Nat}
theorem insertion (n : Nat) (Y : Test L) :
    (stage p (n+1)).prev Y ↔ (stage p n).prev Y ∨ Y=p.mode n := Iff.rfl

theorem includePrev (l : i ≤ j) (Y : Test L) :
    (stage p i).prev Y → (stage p j).prev Y := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    rw [e]; exact fun h => h
  | succ n ih =>
    by_cases b : i=n+1
    · rw [b]; exact fun h => h
    exact fun h => (p.insertion n Y).mpr (Or.inl (ih (by omega) h))

theorem tauAnti (l : i ≤ j) : p.tau j ≤ p.tau i := by
  have y : p.Perp (stage p i).prev (p.mode j) :=
    fun Y u => (select (stage p j)).perp _ (p.includePrev l Y u)
  have t := (p.tauBest i).bound _ y
  rw [p.modeNorm,p.modeEnergy,Semiring.mul_one] at t
  exact t

theorem polesMono (l : i ≤ j) : p.poles i ≤ p.poles j := by
  apply (mul_le_mul_iff_of_pos_right (p.tauPos j)).mp
  rw [p.poleTau]
  exact le_trans (mul_le_mul_of_nonneg_left (p.tauAnti l) (le_of_lt (p.polesPos _)))
    (by rw [p.poleTau]; exact le_refl _)

theorem orth (l : i<j) : p.A (p.mode j) (p.mode i)=0 :=
  (select (stage p j)).perp _ (p.includePrev (show i+1≤j from l) _
    ((p.insertion i _).mpr (Or.inr rfl)))

#print axioms remNorm
#print axioms orth
end Segment

end Short.RI
