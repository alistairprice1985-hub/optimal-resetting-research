import AsymChoice
import AsymCont
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {G F N T Y x K δ : R}

theorem smallX (g : 0 < G) (p : 0 < δ) {H : R} (h : 1+G/δ^2 < H) :
    1 < H ∧ ∀ x, 0 < x → H*x^2=G → x<δ := by
  have t : 0 < δ^2 := by have := mul_pos p p; grind
  have l := cancel G t
  have u : 0 < G/δ^2 := (mul_lt_mul_iff_of_pos_left t).mp (by rw [l]; grind)
  refine ⟨by grind,?_⟩
  intro x hx k
  have v := mul_lt_mul_of_pos_left (show G/δ^2 < H by grind) t
  by_cases b : x<δ
  · exact b
  have i := mul_nonneg (show 0 ≤ x-δ by grind) (show 0 ≤ x+δ by grind)
  have := mul_le_mul_of_nonneg_left (show δ^2 ≤ x^2 by grind) (show 0 ≤ H by grind)
  grind

theorem adjust (hx : 0 < x) (l : x^2 < F) (h : H*x^2=G) (fg : F ≤ G) :
    ∃ K, 1<K ∧ K≤H ∧ (F=G → K=H) ∧ K*x^2=F := by
  have t : 0 < x^2 := by have := mul_pos hx hx; grind
  have e := cancel F t
  refine ⟨F/x^2, (mul_lt_mul_iff_of_pos_left t).mp (by rw [e]; grind),
    (mul_le_mul_iff_of_pos_left t).mp (by rw [e]; grind),?_,by grind⟩
  intro f
  apply le_antisymm
  all_goals apply (mul_le_mul_iff_of_pos_left t).mp
  all_goals rw [e]; grind

theorem finiteThreshold (hc : CompleteUnit R) (q : Choice w.b w.c w.A F N Y)
    (fg : F ≤ G) (eq : 6*G < 1/6 → F=G) :
    ∃ H₀ : R, ∀ H, H₀ < H → 1 < H ∧
      (∃ x : R, 0 < x ∧ H*x^2=G) ∧
      ∀ x, 0 < x → H*x^2=G →
        ∃ z : Params R, Witness w H z ∧ z.Y=Y ∧ z.a=x ∧ z.K≤H ∧ (6*G < 1/6 → z.K=H) := by
  have g := lt_of_lt_of_le q.Fpos fg
  let T := N/G
  have t : 0 < T := by
    unfold T
    rw [Field.div_eq_mul_inv]
    exact mul_pos q.Npos (inv_pos_iff.mpr g)
  obtain ⟨δ,p,u⟩ := C.stable q.Fpos q.Npos (limitGood q T)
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
  obtain ⟨l,f,wit⟩ := u x hx (m x hx j)
  obtain ⟨K,k,a,b,e⟩ := adjust hx f j fg
  have d : H*x^2*T=N := by rw [j]; exact cancel N g
  exact ⟨_,buildWitness hx k hh e d t q.Ypos l wit,rfl,rfl,a,fun r => b (eq r)⟩
#print axioms finiteThreshold
end Asym
