import HighScale
import CountUpper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Moments
variable {D : R} {u v : Nat → R} {m : Nat → R → R} {M : R → Jet R} {F : R → R}

/-- No a priori finite cutoff is imposed on the selected rates. -/
theorem boundedList (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 1 ≤ A) (hd : 1 ≤ D)
    (d : Spectrum K v F) (path : ∀ r, 0 < r → Transfer r (F r) (M r))
    (compat : ∀ r, 0 < r → (M r).d = -m 1 r)
    (der : Ladder m (n+1)) (roots : Roots (Stationary m) n b u)
    (data : ∀ r Z, 0 < r → 1 ≤ K*r → r ≤ 384 → 2*F r = 3 → Z^2 = K*r →
      1 ≤ Z → Count.Analytic m n r K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  obtain ⟨r,p,l,h,e,high⟩ := highRates hc hk d path
  have q : K*r ≤ (K*r)^2 := by
    have := mul_le_mul_of_nonneg_left l (show 0 ≤ K*r by grind)
    grind
  obtain ⟨Z,hz,_,eq⟩ := Count.root_interval hc (a:=(1:R)) zero_lt_one l (by grind) q
  have ub : Z^2 ≤ 384*K := by
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ K by grind)
    grind
  have rates : Roots (Stationary m) n r u := by
    refine ⟨?_,roots.mono,roots.vanish⟩
    intro i hi
    have hp := (roots.range i hi).1
    refine ⟨hp,?_⟩
    have val := roots.vanish i i (Nat.le_refl i) hi rfl
    rw [Nat.sub_self] at val
    change m 1 (u i) = 0 at val
    by_cases g : r ≤ u i
    · have := (high _ g).2.2
      rw [compat _ hp,val] at this
      grind
    grind
  exact Count.upper hc hk hz ub (by rw [eq]; exact le_refl _) ha hd der rates
    (data r Z p l h e eq hz)

#print axioms boundedList

end High
