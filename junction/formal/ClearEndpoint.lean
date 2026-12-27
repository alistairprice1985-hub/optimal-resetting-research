import ClearMain
import ClearJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


open Prism.JunctionLink
variable {K : R} {τ : Nat → R}

theorem emptyFlat (hc : CompleteUnit R) (g : UniformMedium b c 0 0 K) (j : Result g hc f)
    (h : Flat f k) : k=0 := by
  by_cases l : k=0
  · exact l
  obtain ⟨T,p,s⟩ := h
  obtain ⟨u,y⟩ := s 0 (by omega)
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  have v := expansion hc e (1:R)
  obtain ⟨A,a,b₀⟩ := v.shifted hc
  have q : coeffs (1:R) 0=1 := by
    unfold coeffs
    rw [show 2*0=0 by omega,Semiring.pow_zero,Tower.fac]
    exact Field.mul_inv_cancel (by grind)
  have eq (x : R) (hx : 0≤x) : A x=T 0 x := by
    rw [←p x hx]
    by_cases w : x=0
    · rw [w,a.zero v.entire.offset,origin j]
      unfold shift coeffs value Reflect.ratio Reflect.num Reflect.den
      rw [show 2*1=2 by omega,show 2*0+2=2 by omega,show 2-2=0 by omega,
        Semiring.pow_zero,Semiring.pow_zero,show ((2:Nat):R)=2 by exact (Semiring.ofNat_eq_natCast _).symm]
      have m : Tower.fac 2=(2:R) := by
        rw [Tower.fac,Tower.fac,Tower.fac,Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero]; grind
      rw [m,Field.div_eq_mul_inv]
      have t := Field.mul_inv_cancel (a:=(2:R)) (by grind)
      have := Field.mul_inv_cancel (a:=(2:R)*(2-1)*(1+1)) (by grind)
      grind
    have xp : 0<x := by grind
    rw [j.positive x xp]
    obtain ⟨z,hz,r⟩ := DiskProof.positiveRoot hc xp
    have d := b₀ z hz
    rw [bare hc e g hz,q,r] at d
    exact le_antisymm ((mul_le_mul_iff_of_pos_left xp).mp (by grind))
      ((mul_le_mul_iff_of_pos_left xp).mp (by grind))
  obtain ⟨G,d⟩ := v.entire.offset.derived.represent hc
  have z := agreeD (derive hc v.entire.offset a d) u eq 0 (le_refl _)
  have low : 0<delta (shift (coeffs (1:R))) 0 := by
    unfold delta shift coeffs
    exact mul_pos (mul_pos (power_pos zero_lt_one _) (inv_pos_iff.mpr (Tower.pos _))) (cast_pos _)
  have := lt_of_lt_of_le low (d.low (r:=0) (le_refl _))
  grind

/-- Total stationary multiplicity. The positive roots use the signed normalized
    ladder. At zero k is the number of initial ordinary derivatives vanishing. -/
theorem endpointBudget (hc : CompleteUnit R) (g : UniformMedium b c x y K)
    (j : Result g hc f) (r : Roots (Stationary (g.meanTable hc)) n t τ)
    (h : Flat f k) : n+k≤2 := by
  by_cases a : 0<x+y
  · obtain ⟨A,H,B,o,w⟩ := coefficients hc g a j
    exact withOrigin hc g a r (flatD hc o w h)
  obtain ⟨_,_,_,l,i⟩ := g.lengths
  have h₁ : x=0 := by grind
  have h₂ : y=0 := by grind
  subst x y
  rw [emptyFlat hc g j h]
  exact (stationary hc g).count r

#print axioms endpointBudget
end Clear

