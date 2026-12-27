import BackdropRays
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
variable {μ ω : Nat → R} {F G : Triple R}

def Guard (β : Nat → R) (K A : R) (u : C R) :=
  ∃ t, High.Sum (term β (2*mag (real K*u))) t ∧ 4*t≤A^9

theorem Window.center (h : Window t s A u) (z : 1≤t) : Window t s A (real s) := by
  have b := h.budget
  have w := h.ref
  refine ⟨b,?_,?_,w,?_⟩
  · rw [magReal (by grind : 0≤s)]
    have := High.pow_mono (by grind : 1≤A) (show 1≤2 by omega)
    grind
  · rw [magReal (by grind : 0≤s)]; grind
  intro a j
  rw [show real a+real s=real (a+s) by apply Bridge.ext <;> simp <;> grind,magReal (by grind)]
  have k := High.pow_mono (by grind : 1≤A) (show 0≤3 by omega)
  have := mul_le_mul_of_nonneg_right k (show 0≤a+s by grind)
  rw [Semiring.pow_zero] at this; grind

theorem Strong.control (p : Strong (α:=α) (β:=β) (K:=K) F s x e y H)
    (z : H≤x) (w : 1≤t) (h : Window t s A u)
    (v : Size A 9 x (F.val u)) (i : Guard β K A u) (j : Guard β K A (real s)) :
    Controlled (F.atPoint u) A x e y (u-real s) := by
  obtain ⟨c,nn,hy,g⟩ := p
  have a := h.budget
  obtain ⟨d,l,v₁,w₁,g₁,k₁,y₁,x₁⟩ := g A u a h.small i
  have b := (h.center w).small
  obtain ⟨_,_,v₂,w₂,g₂,k₂,y₂,x₂⟩ := g A (real s) a b j
  rw [c.val] at x₂
  rw [c.grad] at y₂
  have r : 0≤x*y := mul_nonneg c.a c.c
  refine ⟨c.a,c.c,v,d,l,H,nn,by have := YLow.product nn nn z hy; grind,?_⟩
  have h₁ : Size A 2 1 u := by unfold Size; have := h.small; have := magNN u; grind
  have h₂ : Size A 2 1 (real s) := by unfold Size; have := magNN (real s); grind
  exact remainder (by grind) h₁ h₂ nn g₁ k₁ g₂ k₂ y₁ y₂ x₁ x₂

theorem Strong.offset (p : Strong (α:=α) (β:=β) (K:=K) F s x e y H)
    (h : Window t s A u) (i : Guard β K A u) (z : 0≤v) :
    Size A 9 (v*e) ((scal v F).d u) ∧ Size A 9 (v*y) ((scal v F).dd u) := by
  obtain ⟨a,b,_⟩ := p.2.2.2 _ _ h.budget h.small i
  exact ⟨(Size.realWeight z).mul a,(Size.realWeight z).mul b⟩

theorem normCap (h : 0<K) (g : ∀ i,6*α (i+1)≤K*α i) (p : α 0=1)
    (u : 1≤x) : K⁻¹*K⁻¹*α 2≤x := by
  apply (mul_le_mul_iff_of_pos_left (mul_pos h h)).mp
  rw [←Semiring.mul_assoc,show K*K*(K⁻¹*K⁻¹)=K*K⁻¹*(K*K⁻¹) by grind,
    Field.mul_inv_cancel (by grind)]
  have i := mul_le_mul_of_nonneg_left (g 0) (le_of_lt h)
  rw [p,Semiring.mul_one] at i
  have := g 1
  have := mul_le_mul_of_nonneg_left u (le_of_lt (mul_pos h h))
  have := mul_pos h h
  grind
#print axioms Strong.control
end Backdrop
end Prism
