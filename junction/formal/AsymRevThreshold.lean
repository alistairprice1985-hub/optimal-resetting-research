import AsymRevChoice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {G F N T Y x K δ : R}
theorem finiteThreshold (hc : CompleteUnit R) (q : Both w.b w.c w.A w.J F N Y)
    (fg : F ≤ G) (eq : 6*G < 1/6 → 6*G<w.J → F=G) :
    ∃ H₀ : R, ∀ H, H₀ < H → 1 < H ∧
      (∃ x : R, 0 < x ∧ H*x^2=G) ∧
      ∀ x, 0 < x → H*x^2=G →
        ∃ z : Params R, Witness w H z ∧ Test w z ∧ z.Y=Y ∧ z.a=x ∧ z.K≤H ∧ (6*G < 1/6 → 6*G<w.J → z.K=H) := by
  have g := lt_of_lt_of_le q.Fpos fg
  let T := N/G
  have t : 0 < T := by
    unfold T
    rw [Field.div_eq_mul_inv]
    exact mul_pos q.Npos (inv_pos_iff.mpr g)
  obtain ⟨δ₁,p₁,u⟩ := C.stable q.Fpos q.Npos (Asym.limitGood q.toChoice T)
  obtain ⟨δ₂,p₂,v⟩ := stable q.Fpos q.Npos (limitGood q T)
  obtain ⟨δ,p,h₁,h₂⟩ := smaller p₁ p₂
  refine ⟨1+G/δ^2,?_⟩
  intro H h
  obtain ⟨hh,m⟩ := smallX g p h
  have ph : 0 < H := by grind
  refine ⟨hh,?_,?_⟩
  · obtain ⟨x,a,b⟩ := DiskProof.positiveRoot hc (show 0 < G/H by
      rw [Field.div_eq_mul_inv]
      exact mul_pos g (inv_pos_iff.mpr ph))
    exact ⟨x,a,by rw [b,cancel G ph]⟩
  intro x hx j
  obtain ⟨l,f,wit⟩ := u x hx (lt_trans (m x hx j) h₁)
  obtain ⟨K,k,a,b,e⟩ := adjust hx f j fg
  have d : H*x^2*T=N := by rw [j]; exact cancel N g
  have g₁ := buildWitness hx k hh e d t q.Ypos l wit
  have g₂ := v x hx (lt_trans (m x hx j) h₂)
  rw [←profileEq hx (show 0 < K by grind) e d] at g₂
  exact ⟨_,g₁,unscale g₁ rfl g₂,rfl,rfl,a,fun r l => b (eq r l)⟩
#print axioms finiteThreshold
end Asym.Rev
