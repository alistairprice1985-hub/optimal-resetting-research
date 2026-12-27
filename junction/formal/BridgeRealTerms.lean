import BridgeKernelStep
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
variable {μ w : Nat → R} {j : YLow.Jet R}

def freq (μ w : Nat → R) (r : R) := fun i => w i*(μ i+r)⁻¹
def residues (w : Nat → R) := fun i => real (w i)

theorem realTerms (h : ∀ i, 0<μ i) (p : 0≤r) (w : Nat → R) :
    terms μ (residues w) (real r) = fun i => real (freq μ w r i) := by
  funext i
  have l : 0<μ i+r := by have := h i; grind
  unfold terms residues freq
  rw [show real (μ i)+real r=real (μ i+r) by apply ext <;> simp <;> grind]
  apply cancel (q:=real (μ i+r)) (by rw [magReal (le_of_lt l)]; exact l)
  rw [times (by rw [magReal (le_of_lt l)]; exact l)]
  have := Field.inv_mul_cancel (a:=μ i+r) (by grind)
  apply ext <;> simp <;> grind

theorem residueEq (h : ∀ i, 0<μ i) (p : 0≤r) (w : Nat → R) (i : Nat) :
    residues w i=real ((μ i+r)*freq μ w r i) := by
  have := Field.inv_mul_cancel (a:=μ i+r) (by have := h i; grind)
  unfold residues freq
  apply ext <;> simp <;> grind

theorem realSum (h : ∀ i, 0<μ i) (p : 0≤r)
    (z : ∀ i, 0≤freq μ w r i) (k : High.Sum (freq μ w r) a) :
    value μ (residues w) (real r)=real a := by
  unfold value
  rw [realTerms h p]
  exact (Summed.ofReal z k).value

theorem baseRegular (hc : CompleteUnit R) (p : 0≤r) (a : High.Mixture r μ (freq μ w r) j)
    (m : ∀ i k, i≤k → μ i≤μ k) : Regular μ (residues w) (real r) := by
  refine ⟨hc,⟨μ 0,a.pole 0,?_⟩,?_⟩
  · intro i
    have := m 0 i (by omega)
    have := a.pole i
    rw [show real (μ i)+real r=real (μ i+r) by apply ext <;> simp <;> grind,
      magReal (by grind)]
    grind
  rw [realTerms a.pole p]
  have e : (fun i => mag (real (freq μ w r i)))=freq μ w r :=
    funext (fun i => magReal (a.mass i))
  refine ⟨j.v,?_⟩
  intro n
  rw [e]
  exact a.val.1 n

noncomputable def arm (μ w : Nat → R) (r : R) (j : YLow.Jet R) : Arm R :=
  ⟨μ,freq μ w r,j,value μ (residues w)⟩

theorem build (hc : CompleteUnit R) (p : 0≤r) (a : High.Mixture r μ (freq μ w r) j)
    (m : ∀ i k, i≤k → μ i≤μ k) (esc : ∀ b, ∃ i, b<μ i) :
    Modes r (arm μ w r j) := by
  refine ⟨a,?_⟩
  intro u h
  obtain ⟨_,g⟩ := gapAway (u:=u) a.pole m esc h
  have v := (baseRegular hc p a m).transfer g
  refine ⟨_,v.sum1.limit,?_⟩
  intro i
  exact (times (g.pos i) _).trans (residueEq a.pole p w i)
#print axioms build
end Pole

end Bridge
