import RegShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

/-- One-sided limits are allowed to disagree with one another and
with the assigned value. Endpoints only use the inward limit. -/
def Sided (L : R) (f : R → R) :=
  ∀ x, Inside L x → ∃ h k : R, ∀ e, 0 < e → ∃ δ, 0 < δ ∧
    ∀ t, Inside L t → x-δ < t → t < x+δ →
      (t < x → -e ≤ f t-h ∧ f t-h ≤ e) ∧
      (x < t → -e ≤ f t-k ∧ f t-k ≤ e)

def SmallOn (x y e : R) (f : R → R) :=
  ∀ i j, x < i → i ≤ j → j < y → -e ≤ f j-f i ∧ f j-f i ≤ e

theorem Sided.small (p : Sided L f) (hx : Inside L x) (he : 0 < e) :
    ∃ δ, 0 < δ ∧ (∀ u, 0 ≤ u → x-δ ≤ u → SmallOn u x e f) ∧
      ∀ v, v ≤ L → v ≤ x+δ → SmallOn x v e f := by
  obtain ⟨a,b,h⟩ := p x hx
  obtain ⟨ε,k,r⟩ := splitTol he (show (0:R) < 2 by grind)
  obtain ⟨δ,l,q⟩ := h ε k
  obtain ⟨m,n⟩ := hx
  refine ⟨δ,l,?_,?_⟩
  · intro u o t i j d g w
    have := (q i ⟨by grind,by grind⟩ (by grind) (by grind)).1 (by grind)
    have := (q j ⟨by grind,by grind⟩ (by grind) (by grind)).1 w
    grind
  intro v o t i j d g w
  have := (q i ⟨by grind,by grind⟩ (by grind) (by grind)).2 d
  have := (q j ⟨by grind,by grind⟩ (by grind) (by grind)).2 (by grind)
  grind

open Classical in
theorem Modulus.extend (m : Modulus x e f F) (he : 0 < e) (_hx : 0 ≤ x)
    (_h : x ≤ y) (hy : y ≤ L) (hk : 0 ≤ K)
    (z : ∀ t, Inside L t → -K ≤ f t ∧ f t ≤ K) (q : SmallOn x y e f) :
    ∃ H, Modulus y e f H := by
  let H := fun t => if t ≤ x then F t else if t < y then F x+2*K else F x+4*K
  refine ⟨H,?_,?_⟩
  · intro a b i j k
    by_cases l : b ≤ x
    · simp only [H,if_pos l,if_pos (le_trans j l)]
      exact m.inc a b i j l
    by_cases o : a ≤ x
    · have := m.inc a x i o (le_refl _)
      unfold H; split <;> split <;> grind
    unfold H; grind
  intro a b i j k
  by_cases l : b ≤ x
  · simp only [H,if_pos l,if_pos (le_trans j l)]
    exact m.diff a b i j l
  have za := z a ⟨i,le_trans j (le_trans k hy)⟩
  have zb := z b ⟨le_trans i j,le_trans k hy⟩
  by_cases o : a ≤ x
  · have := m.inc a x i o (le_refl _)
    unfold H; grind
  by_cases v : b < y
  · have := q a b (by grind) j v
    unfold H; grind
  unfold H; grind

#print axioms Modulus.extend

end Short.RI
