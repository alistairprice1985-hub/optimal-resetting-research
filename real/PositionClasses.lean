import PositionAchieve

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

/-- Quantify over exact-length, capped-length, smooth and intermediate
classes without imposing strong regularity on the upper estimate. -/
def Classes (K b c L₁ L₂ q:ℝ) (F:ℕ→Prop) : Prop :=
  (∀ k,1≤k → Smooth K b c L₁ L₂ q k → F k) ∧
    (∀ k,1≤k → F k → Allowed K b c L₁ L₂ q k)

theorem narrow : Classes K b c L₁ L₂ q (Smooth K b c L₁ L₂ q):=
  ⟨fun _ _ h=>h,fun _ i h=>h.includes i⟩

theorem wide : Classes K b c L₁ L₂ q (Allowed K b c L₁ L₂ q):=
  ⟨fun _ i h=>h.includes i,fun _ _ h=>h⟩

theorem conclude {F:ℕ→Prop} (a:Classes K b c L₁ L₂ q F)
    (lower:∃k:ℕ,1≤k ∧ Smooth K b c L₁ L₂ q k ∧ x≤y*(k:ℝ)) (yp:0≤y)
    (upper:∀m:ℕ, Allowed K b c L₁ L₂ q m → (m:ℝ)≤z) :
    ∃n:ℕ,Largest F n ∧ 1≤n ∧ x≤y*(n:ℝ) ∧ (n:ℝ)≤z:=by
  obtain ⟨k,i,h,t⟩:=lower
  have fk:=a.1 k i h
  have ub (m:ℕ) (p:F m) : (m:ℝ)≤z:=by
    by_cases u:1≤m
    · exact upper m (a.2 m u p)
    exact le_trans (Nat.cast_le.mpr (by omega : m≤k)) (upper k (h.includes i))
  obtain ⟨n,g,w⟩:=peak ⟨k,fk⟩ ub
  have j:=g.2 k fk
  exact ⟨n,g,i.trans j,t.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j) yp),w⟩

/-- Large-barrier order, with absolute constants after the stated
geometric loss on the constructive side. -/
theorem prescribedLarge (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (qt:2≤q) {F:ℕ→Prop} (a:Classes K b c L₁ L₂ q F) :
    ∃n:ℕ, Largest F n ∧ 1≤n ∧
      limitingWeight b c L₁ L₂*(1+Real.log (fixedScale K b c L₁ L₂)/Real.log q)≤2100*n ∧
      (n:ℝ)≤33*(1+Real.log (fixedScale K b c L₁ L₂)/Real.log q):=by
  apply conclude a (large kp bp cp unit l r qt) (by norm_num)
  rintro m ⟨_,_,d,e,_,_,_,g,s⟩
  exact PositionCap.large g bp d e qt s
#print axioms prescribedLarge

end RealRestart.Spacing.PositionBase
