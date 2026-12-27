import TowerFinal
import BackdropSlow
import WitnessOperator
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {d N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

def line (a b : R) : Table R
  | 0,x => (x+a)*b
  | 1,_ => -b
  | _+2,_ => 0

theorem straight (a b : R) (n : Nat) : Moments.Ladder (line a b) n := by
  intro i hi
  cases i with
  | zero =>
    apply Prism.derOf (((Moments.Der.id).add (Moments.Der.const a)).mul (Moments.Der.const b))
    · intro t _; rfl
    intro t _
    rw [line,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ i =>
    cases i with
    | zero =>
      apply Prism.derOf (Moments.Der.const (-b))
      · intro t _; rfl
      intro t _; rw [line]; grind
    | succ i =>
      apply Prism.derOf (Moments.Der.const 0)
      · intro t _; rfl
      intro t _; simp only [line]; grind

theorem polynomial (β : Nat → R) (δ : R) (d : Nat) (h : Ladder F n) :
    ∃ H, Ladder H n ∧ ∀ x, H 0 x=Tower.product β δ d x*F 0 x := by
  induction d with
  | zero => exact ⟨F,h,fun x => by rw [Tower.product]; grind⟩
  | succ d ih =>
    obtain ⟨H,l,e⟩ := ih
    refine ⟨_,Witness.multiply l (straight (β d) ((β d+δ)⁻¹) n),?_⟩
    intro t
    rw [Witness.convZero,e,line,Tower.product]; grind

theorem productFloor (h : 0<δ) (p : ∀ i,i<d → 0<β i) (l : δ≤x) :
    1 ≤ Tower.product β δ d x := by
  induction d with
  | zero => rw [Tower.product];exact le_refl _
  | succ d ih =>
    have a := p d (by omega)
    have b := mul_le_mul_of_nonneg_right (show β d+δ≤x+β d by grind)
      (le_of_lt (inv_pos_iff.mpr (show 0<β d+δ by grind)))
    rw [Field.mul_inv_cancel (by grind)] at b
    rw [Tower.product]
    exact Count.one (ih (by intro i hi; exact p i (by omega))) b

def Alike (ω : Nat → R) (n : Nat) :=
  (∀ i,i<n → 0≤ω i) ∨ (∀ i,i<n → ω i≤0)

theorem singleMono (a : 0<t) (b : 0<x) (l : x≤y) (n : Nat) :
    0 ≤ ((t+y)⁻¹)^(n+1) ∧ ((t+y)⁻¹)^(n+1)≤((t+x)⁻¹)^(n+1) := by
  have p : 0<t+y := by grind
  have q : 0<t+x := by grind
  have pr := inv_pos_iff.mpr p
  have r := mul_le_mul_of_nonneg_left (show t+x≤t+y by grind) (le_of_lt (inv_pos_iff.mpr q))
  rw [Field.inv_mul_cancel (by grind)] at r
  exact ⟨High.pow_nn (le_of_lt pr) _,powWeak (le_of_lt pr)
    ((mul_le_mul_iff_of_pos_right p).mp (by rw [Field.inv_mul_cancel (by grind)]; exact r)) _⟩

theorem chunkMono (h : ∀ i,0<μ i) (p : Alike ω n)
    (b : 0<x) (l : x≤y) (v : Abs (chunk μ ω n k x) M) :
    Abs (chunk μ ω n k y) M := by
  have reg (i : Nat) := singleMono (h i) b l k
  rcases p with a|a
  · refine Abs.ofNonneg ?_ (le_trans ?_ v.2)
    · exact Count.sum_nn (fun i hi => mul_nonneg (a i hi) (reg i).1)
    exact Count.sum_mono (fun i hi => mul_le_mul_of_nonneg_left (reg i).2 (a i hi))
  refine ⟨le_trans v.1 ?_,le_trans ?_ v.nn⟩
  · apply Count.sum_mono
    intro i hi
    have := mul_le_mul_of_nonneg_left (reg i).2 (show 0≤ -ω i by have := a i hi; grind)
    unfold Backdrop.single; grind
  have e : chunk μ ω n k y ≤ partialSum (fun _ => (0:R)) n :=
    Count.sum_mono (fun i hi => mul_nonpos_of_nonpos_of_nonneg (a i hi) (reg i).1)
  rw [constSum] at e; grind

end Horizon
end Prism
