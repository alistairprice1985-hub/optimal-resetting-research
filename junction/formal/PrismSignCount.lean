import PrismSignDisk
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {δ : R} {β ν : Nat → R} {m : Nat} {B₀ : Map R}

open Count
theorem coreFactors (h : 0<δ) (u : ∀ i,i<m → 0<β i ∧ β i≤64*δ) :
    0<Num (256*δ) (fun i => -(β i)) m (32*δ) 0 ∧
    4^m*Num (256*δ) (fun i => -(β i)) m (32*δ) 0≤
      Den (32*δ) (256*δ) (fun i => -(β i)) m (32*δ) 0 := by
  unfold Num Den
  induction m with
  | zero => simp only [prod,Semiring.pow_zero]; grind
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (fun i hi => u i (by omega))
    have v := u n (by omega)
    have a := DiskProof.square (show 0<256*δ by grind)
    have b := square (show 0<32*δ+β n by grind)
    have i : 0<num (256*δ) (-(β n)) (32*δ) 0 := by
      unfold num
      exact mul_pos a (by grind)
    have j : 4*num (256*δ) (-(β n)) (32*δ) 0≤
        den (32*δ) (256*δ) (-(β n)) (32*δ) 0 := by
      have y := mul_pos (show 0<256*δ-2*(32*δ+β n) by grind)
        (show 0<256*δ+2*(32*δ+β n) by grind)
      have := mul_pos a y
      unfold num den
      grind
    have z := Count.product (mul_nonneg (High.pow_nn (by grind) n) (le_of_lt p))
      (show 0≤4*num (256*δ) (-(β n)) (32*δ) 0 by grind) q j
    simp only [prod,Semiring.pow_succ]
    exact ⟨mul_pos p i,by grind⟩

theorem zeroBudget (h : 0<δ) (hc : CompleteUnit R)
    (u : ∀ i,i<m → 0<β i ∧ β i≤64*δ)
    {F : Plane R} (hf : Deflated (32*δ) (256*δ) (fun i => -(β i)) m F)
    (p : 0<F (32*δ) 0)
    (l : ∀ x y,rad (32*δ) x y=(256*δ)^2 → F x y≤4^N*F (32*δ) 0) :
    m≤N := by
  obtain ⟨G,g,t⟩ := hf
  have pt : rad (32*δ) (32*δ) 0≤(256*δ)^2 := by unfold rad; have := sq_nonneg (a:=δ); grind
  have a := coreFactors h u
  have v := t _ _ pt
  have i : 0≤G (32*δ) 0 := by
    apply (mul_le_mul_iff_of_pos_left a.1).mp
    rw [←v,Semiring.mul_zero]
    exact le_of_lt p
  have y : Den (32*δ) (256*δ) (fun i => -(β i)) m (32*δ) 0*G (32*δ) 0≤4^N*F (32*δ) 0 := by
    apply maxPrinciple hc (by grind : 0<256*δ) ((Den.reg _ _ _ _).mul g)
      (mul_nonneg (High.pow_nn (by grind) _) (le_of_lt p)) _ pt
    intro x y q
    have l := l x y q
    rw [t x y (by grind),boundary q] at l
    exact l
  have e := le_trans (mul_le_mul_of_nonneg_right a.2 i) y
  rw [Semiring.mul_assoc,←v] at e
  exact Moments.pow_reflect (by grind) ((mul_le_mul_iff_of_pos_right p).mp e)

end Prism
