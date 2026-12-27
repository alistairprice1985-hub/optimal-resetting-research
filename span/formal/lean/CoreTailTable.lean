import CoreTailTicks

/-!
Each table row in Section 7 has three integer-only sign tests. The first
uses a sign change, the other two use the entire initial sign sequence.
-/
noncomputable section
open Real Polynomial
namespace BrownianSpan.ScaleProof

variable {m : ℕ} {η : ℝ}

theorem tableEntry (e : Endpoints m)
    (prev : IsLeast (rootSet (lagOne (m-1))) η)
    (A b l : ℤ) (ha : 0 ≤ A)
    (ea : (pair A (m-1)).1 < 0)
    (eb : ∀ j : Fin (m+1), 0 < (-1:ℤ)^(j:ℕ) * (pair b j).1)
    (el : ∀ j : Fin (m+1+1), 0 < (1:ℤ)^(j:ℕ) * (pair l j).1) :
    η ≤ (A:ℝ)/1000 ∧ e.b ≤ (b:ℝ)/1000 ∧ (l:ℝ)/1000 ≤ e.ℓ := by
  have ne := signNegative ea
  have hx : 0 ≤ (A:ℝ)/1000 := by positivity
  obtain ⟨t,_,ht,root⟩ := smallZero hx ne le_rfl
  refine ⟨(prev.2 root).trans ht,?_,?_⟩
  · have k := noZero (by norm_num) (signPositive eb) (show eval e.b (lagOne m)=0 from e.old.1)
    norm_num at k
    linarith
  · have k := noZero (by norm_num) (signPositive el) (show eval e.ℓ (lagOne (m+1))=0 from e.first.1)
    norm_num at k
    linarith

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem table4 (e : Endpoints 4)
    (prev : IsLeast (rootSet (lagOne (4-1))) η) :
    η ≤ 936/1000 ∧ e.b ≤ 10954/1000 ∧ 617/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 936 10954 617
    (by decide) (by decide) (by decide) (by decide)

theorem table5 (e : Endpoints 5)
    (prev : IsLeast (rootSet (lagOne (5-1))) η) :
    η ≤ 744/1000 ∧ e.b ≤ 14261/1000 ∧ 527/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 744 14261 527
    (by decide) (by decide) (by decide) (by decide)

theorem table6 (e : Endpoints 6)
    (prev : IsLeast (rootSet (lagOne (6-1))) η) :
    η ≤ 618/1000 ∧ e.b ≤ 17646/1000 ∧ 461/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 618 17646 461
    (by decide) (by decide) (by decide) (by decide)

theorem table7 (e : Endpoints 7)
    (prev : IsLeast (rootSet (lagOne (7-1))) η) :
    η ≤ 528/1000 ∧ e.b ≤ 21093/1000 ∧ 409/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 528 21093 409
    (by decide) (by decide) (by decide) (by decide)

theorem table8 (e : Endpoints 8)
    (prev : IsLeast (rootSet (lagOne (8-1))) η) :
    η ≤ 462/1000 ∧ e.b ≤ 24586/1000 ∧ 368/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 462 24586 368
    (by decide) (by decide) (by decide) (by decide)

theorem table9 (e : Endpoints 9)
    (prev : IsLeast (rootSet (lagOne (9-1))) η) :
    η ≤ 410/1000 ∧ e.b ≤ 28119/1000 ∧ 334/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 410 28119 334
    (by decide) (by decide) (by decide) (by decide)

theorem table10 (e : Endpoints 10)
    (prev : IsLeast (rootSet (lagOne (10-1))) η) :
    η ≤ 369/1000 ∧ e.b ≤ 31683/1000 ∧ 306/1000 ≤ e.ℓ := by
  simpa only [Int.cast_ofNat] using tableEntry e prev 369 31683 306
    (by decide) (by decide) (by decide) (by decide)

theorem largeFirst (e : Endpoints m) (hm : 11 ≤ m) : e.ℓ ≤ 31 / 100 := by
  obtain ⟨t,_,ht,z⟩ := smallZero (by norm_num) elevenNegative (show 11 ≤ m+1 by omega)
  exact (e.first.2 z).trans (by linarith)

#print axioms table10
#print axioms largeFirst
end BrownianSpan.ScaleProof
