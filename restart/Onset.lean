import Elapsed
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain EventPaid
namespace Restart
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r h m : R}

variable {M : Fn R} {ρ : R}

theorem local_eq {B : Fn R} (eq : ∀ y, 0 ≤ y → M t y = B t y) (hr : 0 < r)
    (loc : LocalMin M t r) : LocalMin B t r := by
  obtain ⟨ε,he,ok⟩ := loc
  refine ⟨ε,he,?_⟩
  intro y hy l u
  rw [←eq r (by grind), ←eq y hy]
  exact ok y hy l u

/-- Instantaneous restart. M is specified exclusively by the clock race and
the elapsed event means. The generator must be transient at t=0 as well. -/
theorem instantaneous (hc : CompleteUnit R) (hH : ∀ i j, Good (H i j))
    (nd : xs.Nodup) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (hρ : 0 < ρ) (ok : ∀ t, 0 ≤ t → t < ρ → Admissible H xs p t)
    (model : ∀ t, 0 ≤ t → t < ρ → ∀ r, 0 ≤ r → Elapsed H xs p t 0 r (M t r))
    (nc : ∃ r, 0 < r ∧ M 0 r ≠ M 0 0) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin M t r → 3 ≤ xs.length ∧ r^(xs.length-2) ≤ K*t := by
  have eq (t : R) (ht : 0 ≤ t) (u : t < ρ) (r : R) (hr : 0 ≤ r) :
      M t r = mean H xs p t r :=
    (active_iff hc nd norm (ok t ht u) hr).mp (model t ht u r hr)
  obtain ⟨y,hy,ne⟩ := nc
  rw [eq 0 (by grind) hρ y (by grind), eq 0 (by grind) hρ 0 (by grind)] at ne
  obtain ⟨d,K,hd,hK,b⟩ := FiniteChain.instantaneous H hH xs nd p hp norm ρ hρ
    (fun t l u => (ok t l u).toPhysical nd) ⟨y,hy,ne⟩
  obtain ⟨δ,hδ,x,z⟩ := smaller hd hρ
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r ht u hr v l
  exact b t r ht (by grind) hr (by grind) (local_eq (eq t ht (by grind)) hr l)

/-- Delayed restart. Only the mean h of the fresh charge is fixed at each t.
The charge can be any finite law, including a deterministic cost. -/
theorem delayed (hc : CompleteUnit R) (hH : ∀ i j, Good (H i j))
    (nd : xs.Nodup) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (hρ : 0 < ρ) (ok : ∀ t, 0 ≤ t → t < ρ → Admissible H xs p t)
    {c : R → R} (hh : Good c) (pos : 0 < c 0)
    (model : ∀ t, 0 ≤ t → t < ρ → ∀ r, 0 ≤ r → Elapsed H xs p t (c t) r (M t r)) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin M t r → 2 ≤ xs.length ∧ r^(xs.length-1) ≤ K*t := by
  have eq (t : R) (ht : 0 ≤ t) (u : t < ρ) (r : R) (hr : 0 ≤ r) :
      M t r = Delay.paid c (mean H xs p) t r := by
    have e := model t ht u r hr
    obtain ⟨D,_,_,_,_,pD,_⟩ := e
    have h0 : 0 ≤ c t := pD ▸ D.nonnegative
    exact (elapsed_iff hc nd norm (ok t ht u) hr h0).mp (model t ht u r hr)
  obtain ⟨d,K,hd,hK,b⟩ := FiniteChain.delay H hH xs nd p hp norm ρ hρ
    (fun t l u => (ok t l u).toPhysical nd) c hh pos
  obtain ⟨δ,hδ,x,z⟩ := smaller hd hρ
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r ht u hr v l
  exact b t r ht (by grind) hr (by grind) (local_eq (eq t ht (by grind)) hr l)

#print axioms instantaneous
#print axioms delayed
end Restart
