import HighArm
import HighPole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {μ u p w f : Nat → R} {d : R}

/-- u i is the modulus of μ_i+z, d = τ². The first n poles are cleared.
    f i denotes the modulus of the resulting single summand.
    The mode weights w are evaluated at the reference rate r. -/
structure Cleared (r d : R) (μ u p w f : Nat → R) (n : Nat) : Prop where
  norm : Normalized μ u p d
  radial : ∀ i, μ i-90*d ≤ u i ∧ u i ≤ μ i+90*d
  omitted : ∀ i, n ≤ i → 100*d < μ i
  inside : ∀ i, i < n → f i*(μ i+d) = prod (Omit p i) n * (μ i+r) * w i
  outside : ∀ i, n ≤ i → f i*u i = prod p n * (μ i+r) * w i

theorem amp (m : 0 < a) (hd : 0 < d) (l : d ≤ r)
    (cnd : b = a+d ∨ (100*d < a ∧ a-90*d ≤ b))
    (q : 0 ≤ c ∧ c ≤ A) (mass : 0 ≤ s) (eq : t*b = c*(a+r)*s) :
    d*t ≤ 20*r*A*s := by
  have ⟨pos,e⟩ := radialBound m hd l cnd
  have j := mul_pos hd (show 0 < a+r by grind)
  have v := Count.product (show 0 ≤ d*(a+r) by grind) q.1 e q.2
  have g := mul_le_mul_of_nonneg_right v mass
  apply (mul_le_mul_iff_of_pos_right pos).mp
  rw [Semiring.mul_assoc d t b,eq]
  grind

theorem clearedBounds (hr : d ≤ r) (hd : 0 < d)
    (h : Mixture r μ w x) (g : Cleared r d μ u p w f n) :
    (0 ≤ prod p n ∧ prod p n ≤ 90^n) ∧
    (∀ i, d*f i ≤ 20*r*90^n*w i) ∧
    (∀ k, d*Moments.partialSum f k ≤ 20*r*90^n*x.v) ∧
    (∀ t, Sum f t → d*t ≤ 20*r*90^n*x.v) := by
  have po : ∀ i, 0 ≤ p i ∧ p i ≤ 90 := fun i =>
    upperFactor (h.pole i) hd (g.norm i) (g.radial i).2
  have val : ∀ i, d*f i ≤ 20*r*90^n*w i := by
    intro i
    by_cases z : i < n
    · exact amp (h.pole i) hd hr (Or.inl rfl) (omitQ po i n) (h.mass i) (g.inside i z)
    exact amp (h.pole i) hd hr (Or.inr ⟨g.omitted i (by omega),(g.radial i).1⟩)
      (upperQ po n) (h.mass i) (g.outside i (by omega))
  have partialB : ∀ k, d*Moments.partialSum f k ≤ 20*r*90^n*x.v := by
    intro k
    have b := sum_mono (n:=k) (x:=fun i => d*f i) (y:=fun i => 20*r*90^n*w i)
      (fun i _ => val i)
    rw [sum_scale,sum_scale] at b
    have z := pow_nn (show (0:R) ≤ 90 by grind) n
    exact le_trans b (mul_le_mul_of_nonneg_left (h.val.1 k)
      (mul_nonneg (by grind) z))
  exact ⟨upperQ po n,val,partialB,fun _ hs => mulSup hs.2 hd partialB⟩

#print axioms clearedBounds

end High
