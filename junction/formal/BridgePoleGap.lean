import BridgeSeriesBound
import BridgeArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

namespace Pole
variable {μ : Nat → R}
def Gap (μ : Nat → R) (u : C R) (d : R) :=
  0<d ∧ ∀ i, d≤mag (real (μ i)+u)

theorem Gap.pos (b : Gap μ u d) (i : Nat) : 0<mag (real (μ i)+u) :=
  lt_of_lt_of_le b.1 (b.2 i)

theorem Gap.near (b : Gap μ u d) : ∃ c, 0<c ∧
    At u (fun v => Gap μ v c ∧ mag (v-u)<c) := by
  obtain ⟨c,k,j⟩ := quarter b.1
  refine ⟨c,k,(closeAt u k).imp ?_⟩
  intro v h
  refine ⟨⟨k,?_⟩,h⟩
  intro i
  have l := magSub (real (μ i)+v) (v-u)
  rw [show real (μ i)+v-(v-u)=real (μ i)+u by apply ext <;> simp <;> grind] at l
  have := b.2 i
  grind

theorem gapAway (x : ∀ i, 0<μ i) (m : ∀ i j, i≤j → μ i≤μ j)
    (esc : ∀ b, ∃ n, b<μ n) (j : ∀ i, 0<mag (real (μ i)+u)) : ∃ d, Gap μ u d := by
  obtain ⟨n,k⟩ := esc (mag u+1)
  have e : ∃ d, 0<d ∧ d≤1 ∧ ∀ i, i<n → d≤mag (real (μ i)+u) := by
    clear k
    induction n with
    | zero => exact ⟨1,zero_lt_one,le_refl _,by intro i h; omega⟩
    | succ n ih =>
      obtain ⟨a,b,c,l⟩ := ih
      obtain ⟨d,h,v,z⟩ := smaller b (j n)
      refine ⟨d,h,by grind,?_⟩
      intro i f
      by_cases g : i=n
      · rw [g]; exact le_of_lt z
      exact le_trans (le_of_lt v) (l i (by omega))
  obtain ⟨d,p,v,h⟩ := e
  refine ⟨d,p,?_⟩
  intro i
  by_cases l : i<n
  · exact h i l
  have := m n i (by omega)
  have := (magShift (le_of_lt (x i)) u).1
  grind

theorem distChange (x : R) (u v : C R) :
    mag (real x+u)≤mag (real x+v)+mag (v-u) := by
  have l := magSub (real x+v) (v-u)
  rw [show real x+v-(v-u)=real x+u by apply ext <;> simp <;> grind] at l
  exact l
#print axioms gapAway
end Pole

end Bridge
