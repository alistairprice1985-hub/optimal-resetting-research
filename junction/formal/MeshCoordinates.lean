import RegMass
import BridgePartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Cells
variable {k i j N : Nat}

theorem casts (h : 0<k) : 0<(k:R) := by
  cases k with
  | zero => omega
  | succ n => exact cast_pos _

theorem strictCast (h : i<j) : (i:R)<(j:R) := by
  have := natCast_le_natCast_of_le (R:=R) (i+1) j h
  rw [Semiring.natCast_succ] at this; grind

/-- Choose cuts in a continuous strictly increasing coordinate. -/
theorem cuts (hc : CompleteUnit R) (kpos : 0<k)
    (hl : 0≤a) (h : a<b) (l : b≤L) (p : Pr L F f)
    (m : ∀ x y, a≤x → x<y → y≤b → F x<F y) :
    ∃ t : Nat → R, t 0=a ∧ t k=b ∧
      ∀ i, i<k → a≤t i ∧ t i<t (i+1) ∧ t (i+1)≤b ∧
        (k:R)*(F (t (i+1))-F (t i))=F b-F a := by
  have kp := casts (R:=R) kpos
  have r := m _ _ (le_refl _) h (le_refl _)
  have q := ((p.shift (c:=b-a) hc hl (by grind)).minus
    (Pr.const hc (F a)) hc).scale hc (k:R)
  let T := fun (i : Nat) x => a≤x ∧ x≤b ∧ (k:R)*(F x-F a)=(i:R)*(F b-F a)
  have pick (i : Nat) (j : i≤k) : ∃ x, T i x := by
    obtain ⟨x,⟨v,w⟩,d⟩ := q.crossing (y:=(i:R)*(F b-F a)) hc (by grind) (by
      rw [Semiring.add_zero]
      have := mul_nonneg (cast_nn i) (show 0≤F b-F a by grind)
      grind) (by
      rw [show a+(b-a)=b by grind]
      exact mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le _ _ j) (by grind))
    exact ⟨a+x,by grind,by grind,d⟩
  let t := fun i => if z : i≤k then Classical.choose (pick i z) else b
  have pv (i : Nat) (j : i≤k) : T i (t i) := by
    unfold t; rw [dif_pos j]; exact Classical.choose_spec _
  have t0 : t 0=a := by
    obtain ⟨v,w,d⟩ := pv 0 (by omega)
    rw [Semiring.natCast_zero] at d
    by_cases e : a<t 0
    · have := mul_pos kp (show 0<F (t 0)-F a by have := m _ _ (le_refl _) e w; grind)
      grind
    grind
  have tk : t k=b := by
    obtain ⟨v,w,d⟩ := pv k (by omega)
    by_cases e : t k<b
    · have := mul_lt_mul_of_pos_left
        (show F (t k)-F a<F b-F a by have := m _ _ v e (le_refl _); grind) kp
      grind
    grind
  refine ⟨t,t0,tk,?_⟩
  intro i ik
  obtain ⟨v,w,d⟩ := pv i (by omega)
  obtain ⟨v',w',d'⟩ := pv (i+1) ik
  rw [Semiring.natCast_succ] at d'
  refine ⟨v,?_,w',by grind⟩
  by_cases e : t (i+1)<t i
  · have := mul_lt_mul_of_pos_left (m _ _ v' e w) kp; grind
  by_cases eq : t (i+1)=t i
  · rw [eq] at d'; grind
  grind

theorem concatenate (n m : Nat) (F G : Nat → R) :
    partialSum (Bridge.join n F G) (n+m)=partialSum F n+partialSum G m := by
  induction m with
  | zero =>
    simp only [partialSum,Semiring.add_zero]
    suffices ∀ k, k≤n → partialSum (Bridge.join n F G) k=partialSum F k
      from this n (by omega)
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h
      rw [partialSum,partialSum,ih (by omega)]
      simp [Bridge.join,show k<n by omega]
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,partialSum,show partialSum G (m+1)=partialSum G m+G m from rfl,ih]
    simp [Bridge.join,show ¬n+m<n by omega]
    grind

theorem telescope (F : R → R) (t : Nat → R) (m : Nat) :
    partialSum (fun i => F (t (i+1))-F (t i)) m=F (t m)-F (t 0) := by
  induction m with
  | zero => rw [partialSum]; grind
  | succ m ih => rw [partialSum,ih]; grind

#print axioms cuts
end Cells

end Short.RI
