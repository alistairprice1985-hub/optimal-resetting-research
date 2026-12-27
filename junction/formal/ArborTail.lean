import ArborTransport
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {g : Nat → R → R}

/-- A two-point positive quadrature encodes all finite lower bounds
    in the existing survival interface. It need not be a probability. -/
theorem quadrature (hs : 0<s) (hx : 0<X)
    (h : ∀ j, j≤N → c≤pw (1+X) s (j+1)*g j s) :
    ∃ (I : Nat → (R → R) → R) (q e : R → R),
    (∀ t, 0 ≤ t → c*e t ≤ (1+X)*q t) ∧
    (∀ j, j≤N → ∀ f h, (∀ t, 0 ≤ t → f t ≤ h t) → I j f ≤ I j h) ∧
    (∀ j, j≤N → ∀ (t : R) f, I j (fun y => t*f y) = t*I j f) ∧
    (∀ j, j≤N → I j q = g j s) ∧ 2*s*I 0 e = 1 ∧
    (∀ j, j<N → 2*s*I (j+1) e = I j e) := by
  classical
  let B := fun i => (pw (1+X) s (i+1))⁻¹
  let A := fun i => g i s-c*B i
  let I := fun i (f : R → R) => A i*f 0+B i*f 1
  let q := fun t : R => if t=0 then 1 else c
  let e := fun t : R => if t=0 then 0 else 1+X
  have p : ∀ i, 0<pw (1+X) s (i+1) :=
    fun _ => mul_pos (by grind) (Moments.power_pos (by grind) _)
  have t : ∀ i, pw (1+X) s (i+1)*B i=1 :=
    fun i => Field.mul_inv_cancel (show pw (1+X) s (i+1)≠0 by have := p i; grind)
  have nn : ∀ i, i≤N → 0≤A i := by
    intro i l
    apply (mul_le_mul_iff_of_pos_left (p i)).mp
    have := h i l
    have := congrArg (fun y => c*y) (t i)
    unfold A
    grind
  have z : (1:R)≠0 := by grind
  have ee : ∀ i, I i e=B i*(1+X) := by
    intro i
    simp only [I,e,if_pos rfl,if_neg z]
    grind
  refine ⟨I,q,e,?_,?_,?_,?_,?_,?_⟩
  · intro t _
    unfold q e
    split <;> grind
  · intro i l f h m
    have u := mul_le_mul_of_nonneg_left (m 0 (le_refl _)) (nn i l)
    have v := mul_le_mul_of_nonneg_left (m 1 zero_le_one) (le_of_lt (inv_pos_iff.mpr (p i)))
    change B i*f 1 ≤ B i*h 1 at v
    unfold I
    grind
  · intro i _ t f
    unfold I
    grind
  · intro i _
    simp only [I,q,if_pos rfl,if_neg z]
    unfold A
    grind
  · rw [ee]
    have j := t 0
    unfold pw at j
    rw [Semiring.pow_one] at j
    grind
  intro i _
  rw [ee,ee]
  have j := t (i+1)
  rw [step] at j
  have := t i
  have u := p i
  have z1 : pw (1+X) s (i+1)*(2*s*B (i+1)-B i)=0 := by grind
  have z2 := Field.mul_inv_cancel (show pw (1+X) s (i+1)≠0 by grind)
  have := congrArg (fun x => (pw (1+X) s (i+1))⁻¹*x) z1
  grind

#print axioms quadrature

end Arbor
