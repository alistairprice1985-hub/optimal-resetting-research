import PrismSignIV
import TowerProduct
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

theorem related (h : 0<δ) (p : ∀ i,i<m → 0<β i ∧ β i<x) (l : x≤y) :
    0<Tower.product β δ m (-x)*Tower.product β δ m (-y) := by
  induction m with
  | zero => rw [Tower.product,Tower.product]; grind
  | succ m ih =>
    have q := p m (by omega)
    have e := inv_pos_iff.mpr (show 0<β m+δ by grind)
    have j := mul_pos (mul_pos (show 0<x-β m by grind) e) (mul_pos (show 0<y-β m by grind) e)
    have := mul_pos (ih (fun i hi => p _ (by omega))) j
    rw [Tower.product,Tower.product]; grind

theorem opposite {k' : R} (a : 0<x*k') (b : 0≤x*v) (p : k'*w<0) (t : v≠0) :
    (0<v ∧ w<0) ∨ (v<0 ∧ 0<w) := by
  by_cases l : 0<x
  · have i : 0<k' := by apply (mul_lt_mul_iff_of_pos_left l).mp; grind
    have j : 0≤v := by apply (mul_le_mul_iff_of_pos_left l).mp; grind
    have q : w<0 := by apply (mul_lt_mul_iff_of_pos_left i).mp; grind
    grind
  have e : x≠0 := by intro h; rw [h] at a; grind
  have l : 0< -x := by grind
  have i : 0< -k' := by apply (mul_lt_mul_iff_of_pos_left l).mp; grind
  have j : 0≤ -v := by apply (mul_le_mul_iff_of_pos_left l).mp; grind
  have q : 0<w := by apply (mul_lt_mul_iff_of_pos_left i).mp; grind
  grind

theorem newCut (hc : CompleteUnit R) (h : 0<δ) (q : Keeps f (64*δ))
    (l : x≤y) (p : 0<x) (t : y≤64*δ)
    (b : ∀ i,i<m → 0<β i ∧ β i<x) (e : w=1 ∨ w= -1)
    (v : 0≤w*Tower.product β δ m (-x)*f x) (u : f x≠0)
    (j : w*Tower.product β δ m (-y)*f y<0) :
    ∃ z,x<z ∧ z<y ∧ f z=0 := by
  have d := related h b l
  have a : 0<w*Tower.product β δ m (-x)*(w*Tower.product β δ m (-y)) := by
    rcases e with rfl|rfl <;> grind
  have i : x<y := by
    by_cases t : x=y
    · rw [t] at v; grind
    grind
  rcases opposite a v j u with k|k
  · exact q.cross hc (le_of_lt p) i t k.1 k.2
  obtain ⟨z,l,r,h⟩ := q.neg.cross hc (le_of_lt p) i t (by have := k.1; grind) (by have := k.2; grind)
  exact ⟨z,l,r,by grind⟩

theorem appendProduct {β' : Nat → R} (p : ∀ i,i<m → β' i=β i) :
    Tower.product β' δ m x=Tower.product β δ m x := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Tower.product,Tower.product,p n (by omega),ih (fun i hi => p _ (by omega))]

#print axioms newCut

end Prism
