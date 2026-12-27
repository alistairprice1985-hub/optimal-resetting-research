import Global
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree Chain
namespace Delay
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def paid (h : R → R) (b : Fn R) : Fn R := fun t r => (1+r*h t)*b t r

theorem degreePaid {n : Nat} {h : R → R} {b : Fn R} (hh : Good h) (hb : Fits n b) :
    Fits (n+1) (paid h b) := by
  apply (hb.pad.add ((hb.scale hh).affine (Good.const 0) 1)).eq
  intro t r
  unfold paid
  grind

/-- The witness is nonconstancy of the delayed mean at criticality. -/
theorem delayBound (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0) (h : R → R) (hh : Good h)
    (nc : ∃ r, paid h (B H xs ms p) 0 r*det H xs ms 0 0 ≠
      B H xs ms p 0 0*A H xs ms p 0 r) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      Local (paid h (B H xs ms p)) (A H xs ms p) t r →
      2 ≤ xs.length ∧ r^(xs.length-1) ≤ K*t := by
  obtain ⟨hb,ha⟩ := degree H hH xs nd ms hm p hp norm
  have eq : A H xs ms p 0 0 = det H xs ms 0 0 := by unfold A; grind
  apply ratios (degreePaid hh hb) ha.pad (by rw [eq]; exact hD)
  obtain ⟨r,hr⟩ := nc
  refine ⟨r,?_⟩
  rw [eq,show paid h (B H xs ms p) 0 0 = B H xs ms p 0 0 by unfold paid; grind]
  exact hr
#print axioms delayBound
end Delay
