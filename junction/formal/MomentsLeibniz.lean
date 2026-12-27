import MomentsCalc
open Upper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Normalized successive derivatives up to the indicated order. -/
def Ladder (g : Nat → R → R) (n : Nat) :=
  ∀ i, i < n → Der (g i) (fun x => -((i+1:Nat):R)*g (i+1) x)

theorem derSum {f g : Nat → R → R} {k : Nat}
    (h : ∀ i, i < k → Der (f i) (g i)) :
    Der (fun x => partialSum (fun i => f i x) k)
        (fun x => partialSum (fun i => g i x) k) := by
  induction k with
  | zero => exact Der.const 0
  | succ k ih =>
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

theorem telescope {A f : Nat → R} {u : R} {k : Nat}
    (h : ∀ i, i < k → f i = (i:R)*A i - ((i+1:Nat):R)*A (i+1) - u*A i) :
    partialSum f k = -(k:R)*A k-u*partialSum A k := by
  induction k with
  | zero => simp only [partialSum,Semiring.natCast_zero]; grind
  | succ k ih =>
    rw [partialSum,partialSum,ih (fun i hi => h i (by omega)),h k (by omega)]
    grind

variable {g : Nat → R → R} {n j : Nat}

def convolution (g h : Nat → R → R) (j : Nat) (x : R) :=
  partialSum (fun i => g i x*h (j-i) x) (j+1)

theorem convolution_der {h : Nat → R → R} (d : Ladder g n) (e : Ladder h n) (hj : j < n) :
    Der (convolution g h j) (fun x => -((j+1:Nat):R)*convolution g h (j+1) x) := by
  let f := fun (i : Nat) (x : R) => g i x*h (j-i) x
  let df := fun (i : Nat) (x : R) =>
    -((i+1:Nat):R)*g (i+1) x*h (j-i) x + g i x*(-((j-i+1:Nat):R)*h (j-i+1) x)
  have dd : ∀ i, i < j+1 → Der (f i) (df i) :=
    fun i hi => (d i (by omega)).mul (e (j-i) (by omega))
  apply (derSum dd).eq
  intro x
  let A := fun i => g i x*h (j+1-i) x
  have e : ∀ i, i < j+1 → df i x =
      (i:R)*A i - ((i+1:Nat):R)*A (i+1) - ((j+1:Nat):R)*A i := by
    intro i hi
    have c : ((j-i+1:Nat):R) + (i:R) = ((j+1:Nat):R) := by
      rw [← Semiring.natCast_add,show j-i+1+i=j+1 by omega]
    unfold df A
    rw [show j+1-(i+1)=j-i by omega,show j+1-i=j-i+1 by omega]
    grind
  change partialSum (fun i => df i x) (j+1) = -((j+1:Nat):R)*partialSum A (j+1+1)
  rw [telescope e,show partialSum A (j+1+1) = partialSum A (j+1) + A (j+1) from rfl]
  grind

theorem ladderJ (d : Ladder g (n+1)) : Ladder (J g) n := by
  intro j hj
  have s := ((Der.const ((j+1:Nat):R)).mul (d (j+1) (by omega))).sub
    (convolution_der d d (j:=j) (by omega))
  apply s.eq
  intro x
  change _ = -((j+1:Nat):R)*(((j+1+1:Nat):R)*g (j+1+1) x - convolution g g (j+1) x)
  grind

theorem Ladder.rolle (hc : CompleteUnit R) (d : Ladder g n) (b : R) : Rolle g n b := by
  intro i hi x y hx xy _ l r
  obtain ⟨z,a,c,e⟩ := (d i (by omega)).rolle hc hx xy l r
  refine ⟨z,a,c,?_⟩
  have p := cast_pos (R:=R) i
  have inv := Field.inv_mul_cancel (a:=((i+1:Nat):R)) (by grind)
  grind

theorem Ladder.dec (hc : CompleteUnit R) (d : Ladder g (n+1)) {b : R}
    (p : ∀ i, i ≤ n+1 → ∀ x, 0 < x → x ≤ b → 0 ≤ g i x) : Decreasing g n b := by
  intro i hi x y a u v
  refine ⟨p i (by omega) y (lt_of_lt_of_le a u) v,(d i (by omega)).decreases hc a u ?_⟩
  intro z l r
  have s := p (i+1) (by omega) z (by grind) (by grind)
  exact mul_nonpos_of_nonpos_of_nonneg (by have := cast_pos (R:=R) i; grind) s

/-- Finite-order low-rate count including multiplicity. Only the
    normalized moments, pointwise signs, initial estimate and tail
    comparison are inputs. No separate Rolle or recurrence assumption. -/
theorem count (hc : CompleteUnit R) {x : Nat → R} {b U K L : R} {p : Nat}
    (d : Ladder g (n+1)) (nn : ∀ i, i ≤ n+1 → ∀ y, 0 < y → y ≤ b → 0 ≤ g i y)
    (h : Roots (J g) n b x) (init : g 0 (x 0) ≤ U)
    (hU : 0 < U) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (size : L ≤ 1023*K) (hp : K ≤ (2:R)^p)
    (lo : 2 ≤ n → Tail g n b U K L) : n ≤ 2*p+24 :=
  rootCount h ((ladderJ d).rolle hc b) (d.dec hc nn) init hU hK hL size hp lo

#print axioms count
end Moments
