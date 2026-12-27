import CoreTailContact

/-!
Dominance by the normalized m-site flat law. In particular a contact of
order at least 2m forces the explicit tilt cap 33/(50m).
-/
noncomputable section
open Real ResetSpanCheck
namespace BrownianSpan.Layout

variable {n m : ℕ} (d : Layout n) {ν σ : ℝ}

theorem cardSites : d.tailSites.card = n := by
  rw [tailSites, Finset.card_image_of_injective _ d.inj,Finset.card_univ,Fintype.card_fin]

theorem dominatedByFlat (r : Layout m) (hm : 0 < m)
    (pos : 0 < ν) (pos' : 0 < σ)
    (he : d.time 1 = 1/ν^2) (he' : r.time 1 = 1/σ^2)
    (hd : d.Flat m) (hr : r.Flat m) : ν ≤ σ := by
  by_contra! h
  have gt := pow_lt_pow_left₀ h pos'.le (show 2 ≠ 0 by decide)
  apply noSmaller r.asLaw d.asLaw (sq_pos_of_pos pos') gt
    (.pt (r.flatMiss pos' he' hm hr) (d.flatMiss pos he hm hd)) zero_lt_one
  rw [r.cardSites]
  omega

theorem cappedFrequency (hm : 2 ≤ m) (pos : 0 < ν)
    (he : d.time 1 = 1/ν^2) (hd : d.Flat m) : ν < tiltBound m := by
  obtain ⟨e⟩ := endpointsExist m hm
  obtain ⟨σ,hσ,r,_,_,_,_,he',_,flat,_⟩ := flatUpper e hm
  exact (d.dominatedByFlat r (by omega) pos hσ.1 he he' hd flat).trans_lt hσ.2

theorem lowFirst (hm : 3 ≤ m) (flat : d.Flat m) {a : ℝ}
    (lo : ∀ i, a ≤ d.x i) :
    ∃ η, IsLeast (rootSet (lagOne m)) η ∧ a ≤ η := by
  obtain ⟨e⟩ := endpointsExist (m-1) (by omega : 2 ≤ m-1)
  have h : IsLeast (rootSet (lagOne m)) e.ℓ := by
    have q := e.first
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at q
  obtain ⟨σ,ps,t⟩ := d.flatPotential flat
  obtain ⟨i,hi⟩ := d.lowSite ps t h.1
  exact ⟨e.ℓ,h,(lo i).trans hi.le⟩

#print axioms cappedFrequency
#print axioms lowFirst
end BrownianSpan.Layout
