import InverseArmEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}

theorem tentBox (zp : 0 < z) (xl : 0 ≤ x) : 0 ≤ tent z x ∧ tent z x ≤ z := by
  unfold tent; split <;> grind

namespace Data
variable (h : Data l β g q Z K r)
include h

theorem room (zp : 0 < z) (cut : 8*z*l.mass g=1) : 2*z ≤ n := by
  have := h.positive
  apply (mul_le_mul_iff_of_pos_right h.mp).mp; grind

theorem core (cut : 8*z*l.mass g=1) (xp : Within n x) (u : x ≤ 2*z) :
    1 ≤ 2*q x := by
  by_cases j : 0 < x
  · have k := l.mul _ _ h.sol h.sol
    have e := l.cauchy h.sol k j xp.2
    have p := l.piece 0 x n _ (le_refl _) xp.1 xp.2 (le_refl _) k
    have n1 := l.nonneg k xp.1 xp.2 (le_refl _) (by
      intro y _ _; have := sq_nonneg (a:=g y); grind)
    have s := mul_le_mul_of_nonneg_left
      (show l.A 0 x (fun y => g y*g y) ≤ l.mass g by unfold Integral.mass; grind) xp.1
    have := mul_le_mul_of_nonneg_right u (le_of_lt h.mp)
    have t := h.cumulative x xp
    by_cases w : 2*q x < 1
    · have := mul_pos (show 0 < 2*l.A 0 x g-1 by grind) (show 0 < 2*l.A 0 x g+1 by grind)
      grind
    grind
  rw [show x=0 by have := xp.1; grind,h.start]; grind

theorem areaBound (zp : 0 < z) (cut : 8*z*l.mass g=1) :
    z^2 ≤ K*l.linearTent β z := by
  have s := h.room zp cut
  have k := l.hat z zp s
  have j := le_of_lt h.length
  have v := l.mul _ _ h.density k
  have w := l.mono 0 n _ _ (le_refl _) j (le_refl _) k
    (l.mul _ _ (l.constant K) v) (by
      intro x xl xu
      have := mul_le_mul_of_nonneg_right (h.lower x ⟨xl,xu⟩) (tentBox zp xl).1
      grind)
  rw [l.area zp s,l.scale _ _ _ _ (le_refl _) j (le_refl _) v] at w
  exact w

theorem loadBound (zp : 0 < z) (cut : 8*z*l.mass g=1) :
    l.linearTent β z ≤ 2*l.load β q z := by
  have k := l.hat z zp (h.room zp cut)
  have j := le_of_lt h.length
  have v := l.mul _ _ h.density (l.mul _ _ h.flux k)
  have w := l.mono 0 n _ _ (le_refl _) j (le_refl _) (l.mul _ _ h.density k)
    (l.mul _ _ (l.constant 2) v) (by
      intro x xl xu
      by_cases a : x ≤ 2*z
      · have := mul_le_mul_of_nonneg_right (h.core cut ⟨xl,xu⟩ a)
          (mul_nonneg (h.beta ⟨xl,xu⟩) (tentBox zp xl).1)
        grind
      rw [tent,if_neg (by grind),if_neg a]; grind)
  rw [l.scale _ _ _ _ (le_refl _) j (le_refl _) v] at w
  exact w

theorem weightBound (zp : 0 < z) (cut : 8*z*l.mass g=1) :
    0 ≤ l.weight β z ∧ l.weight β z ≤ z*l.linearTent β z := by
  have k := l.hat z zp (h.room zp cut)
  have j := le_of_lt h.length
  have u := l.mul _ _ h.density (l.mul _ _ k k)
  have v := l.mul _ _ h.density k
  constructor
  · exact l.nonneg u (le_refl _) j (le_refl _) (by
      intro x xl xu; have := (tentBox zp xl).1
      exact mul_nonneg (h.beta ⟨xl,xu⟩) (mul_nonneg this this))
  · have w := l.mono 0 n _ _ (le_refl _) j (le_refl _) u
      (l.mul _ _ (l.constant z) v) (by
        intro x xl xu
        have := mul_le_mul_of_nonneg_left (tentBox zp xl).2
          (mul_nonneg (h.beta ⟨xl,xu⟩) (tentBox zp xl).1)
        grind)
    rw [l.scale _ _ _ _ (le_refl _) j (le_refl _) v] at w
    exact w

theorem testBound (hc : CompleteUnit R) (c : Curve Z) (rp : 0 < r)
    (zp : 0 < z) (cut : 8*z*l.mass g=1) :
    2*(l.load β q z)^2 ≤ (-(Z r).dd)*(2*z+r*l.weight β z) := by
  have v := (h.weightBound zp cut).1
  apply variational (w:=l.weight β z) hc c h.rate (by have := mul_nonneg h.rate v; grind)
  intro t s sp
  apply le_trans (h.test z zp (h.room zp cut) ((s-r)*t) s sp)
  rw [trial,h.energy,h.first c rp]
  grind

#print axioms testBound
end Data
end InverseArm
