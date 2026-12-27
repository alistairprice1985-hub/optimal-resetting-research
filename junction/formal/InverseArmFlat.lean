import InverseArmGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
namespace Data
variable (h : Data l β g q Z K r)
include h

theorem uq (i : Within n x) : q x ≤ 1 := by
  have := l.nonneg h.sol (le_refl _) i.1 i.2 (by
    intro t tl tu; exact h.gn _ ⟨tl,le_trans tu i.2⟩)
  rw [h.cumulative x i]; grind

theorem terminal (i : Within n x) : g n ≤ g x := by
  have z := l.nonneg (l.mul _ _ h.density (l.mul _ _ h.sol h.flux)) i.1 i.2 (le_refl _) (by
    intro y yl yu
    have j : Within n y := ⟨le_trans i.1 yl,yu⟩
    exact mul_nonneg (h.beta j) (mul_nonneg (h.gn _ j) (h.qn _ j)))
  by_cases a : g x < g n
  · have := mul_pos (show 0<g n-g x by grind)
      (show 0<g n+g x by have := h.gn x i; grind)
    have := mul_nonneg h.rate z
    have := h.squareSol x i
    grind
  grind

theorem terminalSmall : n*g n ≤ 1 := by
  have np := le_of_lt h.length
  have u := l.mono 0 n _ _ (le_refl _) np (le_refl _) (l.constant (g n)) h.sol
    (fun _ xl xu => h.terminal ⟨xl,xu⟩)
  rw [l.unit _ _ _ (le_refl _) np (le_refl _),h.norm] at u; grind

theorem upperSquare (cap : ∀ x, Within n x → β x ≤ 1) (i : Within n x) :
    g x^2 ≤ g n^2+r := by
  have a := l.mul _ _ h.sol h.flux
  have b := l.mono x n _ _ i.1 i.2 (le_refl _) (l.mul _ _ h.density a) a
    (by
      intro y yl yu
      have j : Within n y := ⟨le_trans i.1 yl,yu⟩
      have := mul_le_mul_of_nonneg_right (cap _ j) (mul_nonneg (h.gn _ j) (h.qn _ j))
      grind)
  have c := h.squareSol x i
  have d := h.squareFlux x i
  have := mul_nonneg (show 0≤1-q x by have := h.uq i; grind)
    (show 0≤1+q x by have := h.qn x i; grind)
  have := mul_le_mul_of_nonneg_left (show 2*l.A x n (fun y => β y*(g y*q y)) ≤ 1 by grind) h.rate
  grind

theorem scaled (cap : ∀ x, Within n x → β x ≤ 1) (i : Within n x) :
    n*g x ≤ 1+n*n*r := by
  have np := le_of_lt h.length
  have a := mul_le_mul_of_nonneg_left (h.upperSquare cap i) (mul_nonneg np np)
  have b := h.terminalSmall
  have c := mul_nonneg np (h.gn n ⟨np,le_refl _⟩)
  have := mul_le_mul_of_nonneg_left b c
  have d := sq_nonneg (a:=n*g x-1)
  have := mul_nonneg (mul_nonneg np np) h.rate
  grind

theorem lowerFlux (cap : ∀ x, Within n x → β x ≤ 1) (i : Within n x) :
    1-x*n⁻¹ ≤ q x+n*n*r := by
  have np := h.length
  have b := l.mono 0 x _ _ (le_refl _) i.1 i.2 (l.mul _ _ (l.constant n) h.sol)
    (l.constant (1+n*n*r)) (by
      intro t tl tu; exact h.scaled cap ⟨tl,le_trans tu i.2⟩)
  rw [l.unit _ _ _ (le_refl _) i.1 i.2,l.scale _ _ _ _ (le_refl _) i.1 i.2 h.sol] at b
  have := mul_le_mul_of_nonneg_right i.2 (mul_nonneg (mul_nonneg (le_of_lt np) (le_of_lt np)) h.rate)
  have := congrArg (·*x) (Field.inv_mul_cancel (show n≠0 by grind))
  rw [h.cumulative _ i]
  apply (mul_le_mul_iff_of_pos_left np).mp; grind
end Data

namespace Data
variable (h : Data l β g q Z K 0)
include h

theorem flat (i : Within n x) : g x=g n := by
  by_cases a : g n < g x
  · have := mul_pos (show 0<g x-g n by grind)
      (show 0<g x+g n by have := h.gn n ⟨le_of_lt h.length,le_refl _⟩; grind)
    have := h.squareSol _ i; grind
  have := h.terminal i; grind

theorem prefixMass (i : Within n x) : l.A 0 x g=x*g n := by
  rw [l.eq h.sol (l.constant (g n)) (le_refl _) i.1 i.2
    (by intro t tl tu; exact h.flat ⟨tl,le_trans tu i.2⟩),
    l.unit _ _ _ (le_refl _) i.1 i.2]; grind

theorem gn0 : g n=n⁻¹ := by
  have j := h.prefixMass (x:=n) ⟨le_of_lt h.length,le_refl _⟩
  rw [h.norm] at j
  have np := h.length
  have := Field.inv_mul_cancel (show n≠0 by grind)
  have := congrArg (·*n⁻¹) j
  have := congrArg (·*g n) (Field.inv_mul_cancel (show n≠0 by grind))
  grind

theorem line (i : Within n x) : q x=1-x*n⁻¹ := by
  rw [h.cumulative x i,h.prefixMass i,h.gn0]

theorem value0 : (Z 0).v=n⁻¹ := by
  rw [h.energy]
  unfold Integral.mass
  rw [l.eq (l.mul _ _ h.sol h.sol) (l.mul _ _ (l.constant (g n)) h.sol)
    (le_refl _) (le_of_lt h.length) (le_refl _) (by
      intro t tl tu; rw [h.flat (x:=t) ⟨tl,tu⟩]),
    l.scale _ _ _ _ (le_refl _) (le_of_lt h.length) (le_refl _) h.sol,h.norm,h.gn0]
  grind
end Data
#print axioms Data.value0
end InverseArm
