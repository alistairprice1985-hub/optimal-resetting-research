import CoreIntegralInterpolation
import CoreDistribution
import GapMinima

/-!
The quantitative endpoint obstruction with the cumulative estimate
discharged. The input prescribes the two contacts of the actual mean
time. No global optimality assumption is needed, since the two blocks
saturate the finite-layout zero count.
-/
noncomputable section
open Polynomial
namespace BrownianSpan.Layout
open BrownianSpan.Obstruction
variable {n : ℕ} {d : Layout n} {a B s c b : ℝ} {P : ℝ[X]}

theorem Pair.optimal (e : d.Pair s c (n-1)) (size : 2 ≤ n) (hs : s < 1) :
    d.Minimizer 1 := by
  let S : Finset ℝ := {s,1}
  let m := fun q => if q = s then 1 else n-1
  have hc : 0 < c := e.fast ▸ d.timePositive
  have split (q : ℝ) (hq : q ∈ S) : q = s ∨ q = 1 := by simpa [S] using hq
  have pos : ∀ q ∈ S, 0 < q := by
    intro q hq
    rcases split _ hq with rfl|rfl
    · exact e.sp
    · exact zero_lt_one
  have mp : ∀ q ∈ S, 0 < m q := by
    intro q _
    unfold m
    split <;> omega
  have sum : ∑ q ∈ S, m q = n := by
    simp [S,m,hs.ne,hs.ne']
    omega
  have jets : ∀ q ∈ S, ∀ k < 2*m q, iteratedDeriv k (d.excess c) q = 0 := by
    intro q hq
    rcases split _ hq with rfl|rfl
    · simpa only [m,if_true,mul_one] using d.doubleZero e.slow e.still
    · simp only [m,if_neg hs.ne']
      intro k hk
      cases k with
      | zero => simp [excess,e.fast]
      | succ k =>
        unfold excess
        rw [iteratedDeriv_const_add (Nat.succ_pos _),e.flat _ (Nat.succ_pos _) hk]
  obtain ⟨outside,eqJets⟩ := d.saturation hc pos mp sum jets
  refine ⟨zero_lt_one,?_⟩
  intro t ht
  rw [e.fast]
  by_cases z : t ∈ S
  · exact (eqJets t z).1.ge
  · exact (outside t ht z).le

theorem Pair.globalObstruction (e : d.Pair s c (n-1)) (hs : s < 1)
    (ends : d.Edges a B) (cap : SpanCap n a B)
    (p : d.Interpolates a B s b P) :
    0 < a^3/(6*(d.meanSite-a/2)) ∧
    a^3/(6*(d.meanSite-a/2)) ≤ c * d.variation s b P :=
  e.quantitative ends p (d.distributionBound ends.size ends.pos ends.lo ends.top
    cap e.flat (e.optimal ends.size hs).2)

theorem Pair.strict (e : d.Pair s c (n-1)) (hs : s < 1)
    (ends : d.Edges a B) (cap : SpanCap n a B)
    (p : d.Interpolates a B s b P) : 0 < d.variation s b P := by
  obtain ⟨l,u⟩ := e.globalObstruction hs ends cap p
  have hc : 0 < c := e.fast ▸ d.timePositive
  exact pos_of_mul_pos_right (l.trans_le u) hc.le

/-- The unique endpoint interpolation test exists. Its mean dilation
derivative is strictly positive in the entire prescribed span range. -/
theorem Pair.variationTheorem (e : d.Pair s c (n-1)) (hs : s < 1)
    (ends : d.Edges a B) (cap : SpanCap n a B) :
    ∃! z : ℝ × ℝ[X], d.Interpolates a B s z.1 z.2 ∧
      0 < d.variation s z.1 z.2 := by
  obtain ⟨b,P,p⟩ := ends.testExists hs
  refine ⟨(b,P),⟨p,e.strict hs ends cap p⟩,?_⟩
  intro z hz
  have r := ends.testUnique hs hz.1 p
  exact Prod.ext r.1 r.2

/-- Direct entry point for a fast optimum of order at least 2(n−1)
and any slower optimum. -/
theorem obstructMinimizers (ends : d.Edges a B) (cap : SpanCap n a B)
    (hs : s < 1) (slow : d.Minimizer s) (fast : d.Minimizer 1)
    (flat : d.Flat (n-1)) :
    ∃! z : ℝ × ℝ[X], d.Interpolates a B s z.1 z.2 ∧
      0 < d.variation s z.1 z.2 := by
  have pair : d.Pair s (d.time 1) (n-1) :=
    ⟨slow.1,le_antisymm (slow.2 _ fast.1) (fast.2 _ slow.1),
      d.minimizerStationary slow,rfl,flat⟩
  exact pair.variationTheorem hs ends cap

#print axioms Pair.globalObstruction
#print axioms Pair.variationTheorem
#print axioms obstructMinimizers
end BrownianSpan.Layout
