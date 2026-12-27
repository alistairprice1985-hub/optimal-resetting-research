import GapContact

/-!
An unconditional m-site flat layout below the next Laguerre threshold.
No splitting or exponent-compression hypothesis is needed here.
-/
noncomputable section
open Real Set
namespace BrownianSpan

variable {m : ℕ}

theorem flatUpper (e : Endpoints m) (hm : 2 ≤ m) :
    ∃ ν ∈ Ioo 0 (tiltBound m), ∃ a : Layout m,
      a.tilt.Matches ν (2*m) ∧
      (∀ i, floorNode e ≤ a.x i ∧ a.x i ≤ e.b) ∧
      (∀ i j, a.x i/a.x j ≤ e.b/floorNode e) ∧
      e.b/floorNode e < e.v/e.ℓ ∧
      a.time 1 = 1/ν^2 ∧
      (∀ q : ℝ, 0 < q → q ≠ 1 → a.time 1 < a.time q) ∧
      (∀ k : ℕ, 0 < k → k < 2*m → iteratedDeriv k a.time 1 = 0) ∧
      0 < iteratedDeriv (2*m) a.time 1 := by
  obtain ⟨ν,hν,a,sites,_,rule⟩ := finiteLayout e hm
  obtain ⟨eq,lt⟩ := a.optimum (by omega) hν.1 rule
  exact ⟨ν,hν,a,rule,sites,fun i j => div_le_div₀ e.oldPos.le (sites i).2
    (floorPos e hm) (sites j).1,e.compare hm,eq,fun q hq ne => eq.trans_lt (lt q hq ne),
    a.exactOrder ν (by omega) hν.1 rule⟩

theorem flatExistence (m : ℕ) (hm : 2 ≤ m) :
    ∃ (e : Endpoints m) (a : Layout m),
      (∀ i j, a.x i/a.x j ≤ e.b/floorNode e) ∧
      e.b/floorNode e < e.v/e.ℓ ∧
      (∀ q : ℝ, 0 < q → q ≠ 1 → a.time 1 < a.time q) ∧
      (∀ k : ℕ, 0 < k → k < 2*m → iteratedDeriv k a.time 1 = 0) ∧
      0 < iteratedDeriv (2*m) a.time 1 := by
  obtain ⟨e⟩ := endpointsExist m hm
  obtain ⟨_,_,a,_,_,ratio,h,_,w⟩ := flatUpper e hm
  exact ⟨e,a,ratio,h,w⟩

#print axioms flatUpper
#print axioms flatExistence
end BrownianSpan

