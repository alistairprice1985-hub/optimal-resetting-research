import BackdropFactors
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}
theorem wideFact (p : 0<a) (w : 1024000*a^2=1)
    (l : a≤4*u.re) : ∀ μ : R,0<μ →
    μ+a^2≤(2^80*(1+mag u))^3*mag (real μ+u*u) := by
  let B : R := 2^80*(1+mag u)
  have d := magNN u
  have y := sq_nonneg (a:=mag u)
  intro μ m
  have ha := square p
  have z := DiskProof.powWeak (le_of_lt p) l 2
  let T := 1+(mag u)^2
  have ht : 0<T := by unfold T; grind
  obtain ⟨b,c⟩ := High.halfFactor (show 0<u.re by grind) (show 0<μ by grind)
    (magNN _) d (magSq u) (shiftSquare μ u) ht (by unfold T; grind)
  have r : 9*T*16384000≤B^3 := by
    have t₀ : 9*T*16384000≤B^2 := by unfold B T; grind
    exact le_trans t₀ (High.pow_mono (by unfold B; grind) (by omega))
  have n := mul_le_mul_of_nonneg_right r (le_of_lt b)
  have j : 1≤16384000*u.re^2 := by grind
  have x : 0≤μ+T := by grind
  have := mul_le_mul_of_nonneg_right j x
  change μ+a^2≤B^3*mag (real μ+u*u)
  have : a^2≤T := by unfold T; grind
  grind


variable {m : R}
theorem openFact (h : Window t s A u) (l : 0<m)
    (v : m+s≤A^3*mag (real m+u)) :
    0<mag (real m+u) ∧ Size A 3 1 (den u s m) ∧
    0≤(m+s)⁻¹ ∧ (m+s)⁻¹≤A^15 ∧ mag (base u s (m+s)⁻¹)≤A^15 := by
  have d := h.ref
  have b := h.budget
  have a := h.small
  have i := magNN u
  have p : 0<m+s := by grind
  have q : 0<mag (real m+u) := by
    have := magNN (real m+u)
    by_cases r : mag (real m+u)=0
    · rw [r] at v; grind
    grind
  have x := le_of_lt (inv_pos_iff.mpr p)
  have k : (m+s)⁻¹≤A := by
    have e := Field.inv_mul_cancel (a:=m+s) (by grind)
    have := mul_le_mul_of_nonneg_right (show 1≤1024000*(m+s) by grind) x
    grind
  refine ⟨q,?_,x,le_trans k (by have := High.pow_mono (show 1≤A by grind) (show 1≤15 by omega); grind),?_⟩
  · unfold Size den
    rw [Semiring.mul_one]
    apply (mul_le_mul_iff_of_pos_right q).mp
    rw [Pole.magQuot q,magReal (le_of_lt p)]
    exact v
  have z : Size A 2 1 (u-real s) := by
    have y := magSub u (real s)
    rw [magReal (by grind : 0≤s)] at y
    unfold Size; grind
  have f := z.times (Size.mk (show mag (real (m+s)⁻¹)≤A by rw [magReal x]; exact k))
  have g : Size A 3 1 (real 1) :=
    (Size.mk (show mag (real (1:R))≤A by rw [magReal zero_le_one]; grind)).up (by grind) (by omega)
  have := (Size.sum (by grind) g f).up (by grind) (show 4≤15 by omega)
  unfold base; unfold Size at this; rw [Semiring.mul_one] at this; exact this
#print axioms openFact
end Backdrop
end Prism
