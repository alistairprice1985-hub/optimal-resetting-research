import PrismLimit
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
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

theorem distBound (q : Summed ξ z₀) (u : Summed η z₁)
    (h : ∀ i,mag (ξ i-η i)≤B*α i) (b : 0≤B)
    (v : ∀ n,Moments.partialSum α n≤A) : mag (z₀-z₁) ≤ B*A := by
  have g : ∀ a b : C R,a-real 0*b=a := by intros; apply Bridge.ext <;> simp <;> grind
  have t : ∀ n,total ξ n-total η n=total (fun i => ξ i-η i) n := by
    intro n
    induction n with
    | zero => simp only [total]; apply Bridge.ext <;> simp <;> grind
    | succ n ih =>
      rw [total,total,total,←ih]
      apply Bridge.ext <;> simp <;> grind
  have e := pass (z₃:=real 0) (B:=B*A) q u u (by
    intro n
    rw [g,t]
    apply le_trans (magTotal _ _)
    apply le_trans (Count.sum_mono (x:=fun i => mag (ξ i-η i)) (y:=fun i => B*α i)
      (fun i _ => h i))
    rw [Count.sum_scale α]
    exact mul_le_mul_of_nonneg_left (v n) b)
  rw [g] at e
  exact e

theorem localBox (z : C R) (p : 0<e) : At z (fun u => mag (u-z)<e) := by
  obtain ⟨δ,h,k⟩ := quarter p
  refine ⟨δ,h,?_⟩
  intro x y i j
  unfold Close at i j
  have t := inBox (u:=C.mk x y-z) h (by simp; grind) (by simp; grind)
  grind

theorem closeLip (u : C R) (l : 0≤A)
    (w : ∀ z,mag (z-u)<1 → mag (f₀ z-f₀ u)≤mag (z-u)*A) : Smooth0 f₀ u := by
  have h : ∀ e,0<e → At u (fun z => mag (f₀ z-f₀ u)<e) := by
    intro e p
    have y : 0<A+1 := by grind
    obtain ⟨δ,b,c,d⟩ := smaller (zero_lt_one (R:=R)) (mul_pos p (inv_pos_iff.mpr y))
    have k := (lt_mul_inv_iff_mul_lt _ _ y).mp d
    apply (localBox u b).imp
    intro z t
    have := mul_le_mul_of_nonneg_right (le_of_lt t) l
    have := w z (by grind)
    grind
  constructor
  · intro e p
    apply Near.imp (h e p)
    intro i j k
    have g := (coordinates (f₀ ⟨i,j⟩-f₀ u)).1
    change Close (f₀ u).re e (f₀ ⟨i,j⟩).re
    unfold Close
    simp only [subRe] at g
    grind
  intro e p
  apply Near.imp (h e p)
  intro i j k
  have g := (coordinates (f₀ ⟨i,j⟩-f₀ u)).2
  change Close (f₀ u).im e (f₀ ⟨i,j⟩).im
  unfold Close
  simp only [subIm] at g
  grind

end Prism
