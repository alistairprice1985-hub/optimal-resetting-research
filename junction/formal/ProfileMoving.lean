import ProfileCut
import OpticJoinFinal
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y K : R} {n k j i m : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Brouwer

namespace Cells
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
  {F : (Nat → R) → Stage R} {a₁ b₁ c₁ T U₁ : (Nat → R) → R}
  {f g : R → R} {V₁ : (Nat → R) → R → R}


/-- On two possibly different domains use the common initial interval
    and control the unshared piece by the endpoint displacement. -/
theorem compareI (hc : CompleteUnit R) (l : Reg x f) (r : Reg y g)
    (h : Inside X x) (j : Inside X y) (k : 0≤K) (i : 0≤d)
    (b : ∀ t, Inside x t → -K≤f t ∧ f t≤K)
    (c : ∀ t, Inside y t → -K≤g t ∧ g t≤K)
    (u : -d≤x-y ∧ x-y≤d)
    (v : ∀ t, Inside x t → Inside y t → -d≤f t-g t ∧ f t-g t≤d) :
    -((X+2*K)*d)≤I f x-I g y ∧ I f x-I g y≤(X+2*K)*d := by
  let z := cut x y
  have p : 0≤z ∧ z≤x ∧ z≤y := bounds h.1 j.1
  have a : x-z≤d ∧ y-z≤d := by
    unfold z cut; split <;> grind
  have s := (Pr.primitive l hc).lip hc b p.1 p.2.1 (le_refl _)
  have t := (Pr.primitive r hc).lip hc c p.1 p.2.2 (le_refl _)
  have sl := l.restrict p.2.1
  have sr := r.restrict p.2.2
  have q := (Pr.primitive (sl.sub sr) hc).increment (x:=-d) (y:=d)
    hc (le_refl _) p.1 (le_refl _) (fun t i f => v t
    ⟨i,le_trans f p.2.1⟩ ⟨i,le_trans f p.2.2⟩)
  rw [(sl.sub sr).zero hc p.1,sl.subI sr hc ⟨p.1,le_refl _⟩] at q
  have := mul_le_mul_of_nonneg_left a.1 k
  have := mul_le_mul_of_nonneg_left a.2 k
  have := mul_le_mul_of_nonneg_right (le_trans p.2.1 h.2) i
  grind

def OnOverlap (n : Nat) (A : (Nat → R) → Prop) (T : (Nat → R) → R)
    (V : (Nat → R) → R → R) :=
  ∀ p, A p → ∀ e, 0<e → ∃ d, 0<d ∧ ∀ q, A q → Near n d p q →
    ∀ t, Inside (T p) t → Inside (T q) t → -e≤V p t-V q t ∧ V p t-V q t≤e

theorem moving (hc : CompleteUnit R) (hx : 0<X) (k : 0≤K) (s : Scalar n A T)
    (l : ∀ p, A p → Inside X (T p))
    (r : ∀ p, A p → Reg (T p) (V₁ p))
    (b : ∀ p, A p → ∀ t, Inside (T p) t → -K≤V₁ p t ∧ V₁ p t≤K)
    (m : OnOverlap n A T V₁) :
    Scalar n A (fun p => I (V₁ p) (T p)) := by
  intro p a e ep
  have d := mul_pos (inv_pos_iff.mpr (show 0<X+2*K by grind)) ep
  obtain ⟨d₁,u₁,v₁⟩ := m p a _ d
  obtain ⟨d₂,u₂,v₂⟩ := s p a _ d
  obtain ⟨δ,i,j,w⟩ := smaller u₁ u₂
  refine ⟨δ,i,?_⟩
  intro q z o
  have x := compareI hc (r p a) (r q z) (l p a) (l q z) k (le_of_lt d) (b p a) (b q z)
    (v₂ q z (o.mono (le_of_lt w))) (v₁ q z (o.mono (le_of_lt j)))
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul] at x
  exact x
end Cells
end Optical

