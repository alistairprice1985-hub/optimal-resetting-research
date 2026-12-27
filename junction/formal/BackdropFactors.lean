import BackdropWindow
import BackdropShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)

variable {m : R}
def base (u : C R) (s ν : R) := real 1+(u-real s)*real ν
def den (u : C R) (s m : R) := Pole.quot (real (m+s)) (real m+u)

theorem denId (h : 0<m+s) (l : 0<mag (real m+u)) :
    base u s (m+s)⁻¹*den u s m=real 1 ∧
    den u s m*real (m+s)⁻¹*(real m+u)=real 1 := by
  have v := Field.inv_mul_cancel (a:=m+s) (by grind)
  have d : den u s m*(real m+u)=real (m+s) := Pole.times l _
  have a : base u s (m+s)⁻¹=(real m+u)*real (m+s)⁻¹ := by
    unfold base
    apply Bridge.ext <;> simp <;> grind
  have y : den u s m*real (m+s)⁻¹*(real m+u)=real 1 := by
    rw [show ∀ q : C R,q*real (m+s)⁻¹*(real m+u)=q*(real m+u)*real (m+s)⁻¹ by
        intro q; apply Bridge.ext <;> simp <;> grind,d]
    apply Bridge.ext <;> simp <;> grind
  exact ⟨by rw [a,←y]; apply Bridge.ext <;> simp <;> grind,y⟩

theorem denFact (h : Window t s A u) (l : 32*s≤m) :
    0<mag (real m+u) ∧ Size A 3 1 (den u s m) ∧
    0≤(m+s)⁻¹ ∧ (m+s)⁻¹≤A^15 ∧ mag (base u s (m+s)⁻¹)≤A^15 := by
  have v := h.factor _ l
  have d := h.ref
  have b := h.budget
  have a := h.small
  have i := magNN u
  have p : 0<m+s := by grind
  have q : 0<mag (real m+u) := by
    have := magNN (real m+u)
    by_cases r : mag (real m+u)=0
    · rw [r] at v; grind
    grind
  have x := le_of_lt (inv_pos_iff.mpr p)
  have k : (m+s)⁻¹≤A := by
    have e := Field.inv_mul_cancel (a:=m+s) (by grind)
    have := mul_le_mul_of_nonneg_right (show 1≤1024000*(m+s) by grind) x
    grind
  refine ⟨q,?_,x,le_trans k (by have := High.pow_mono (show 1≤A by grind) (show 1≤15 by omega); grind),?_⟩
  · unfold Size den
    rw [Semiring.mul_one]
    apply (mul_le_mul_iff_of_pos_right q).mp
    rw [Pole.magQuot q,magReal (le_of_lt p)]
    exact v
  have z : Size A 2 1 (u-real s) := by
    have y := magSub u (real s)
    rw [magReal (by grind : 0≤s)] at y
    unfold Size; grind
  have f := z.times (Size.mk (show mag (real (m+s)⁻¹)≤A by rw [magReal x]; exact k))
  have g : Size A 3 1 (real 1) :=
    (Size.mk (show mag (real (1:R))≤A by rw [magReal zero_le_one]; grind)).up (by grind) (by omega)
  have := (Size.sum (by grind) g f).up (by grind) (show 4≤15 by omega)
  unfold base; unfold Size at this; rw [Semiring.mul_one] at this; exact this
#print axioms denFact
end Backdrop
end Prism
