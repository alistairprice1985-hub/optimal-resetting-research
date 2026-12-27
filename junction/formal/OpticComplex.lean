import OpticCP
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
variable {F G f g : R → C R} {w w' : R → R} {js : List (Tile R)}
theorem Fitted.complexSignal (h : Fitted B L js w) (hc : CompleteUnit R)
    (c : ∀ J ∈ js, Phase J z W) (p : Ode z B w (width js+L) F G)
    (u : G (width js+L)=real 0) (q : Ode z B w' L f g)
    (j : ∀ x,0<x → x<L → w' x=B*1024)
    (a : f 0=real 1) (b : g L=real 0) (l : 0≤L) (t : 0<B) :
    ∃ U, Signal z W (F 0) (real 0-G 0) U ((real 0-g 0)*U) js := by
  induction js generalizing w F G with
  | nil =>
    rw [Fitted] at h
    rw [width,show (0:R)+L=L by grind] at p u
    have m := p.terminal q hc l (by intro x i k;rw [h x i k,j x i k]) u b a
    refine ⟨F 0,rfl,?_⟩
    rw [m]
    apply Bridge.ext <;> simp <;> grind
  | cons J js ih =>
    rw [Fitted] at h
    rw [width,Semiring.add_assoc] at p u
    have t0 : Ode z B (fun x => w (J.len+x)) (width js+L)
        (fun x => F (J.len+x)) (fun x => G (J.len+x)) :=
      ⟨p.first.shift hc h.1 (le_refl _),p.second.shift hc h.1 (le_refl _)⟩
    obtain ⟨U,d⟩ := ih h.2.2 (fun j hj => c j (List.mem_cons.mpr (Or.inr hj))) t0 u
    rw [Semiring.add_zero] at d
    obtain ⟨T,v,e0,e1⟩ := c J (List.mem_cons.mpr (Or.inl rfl))
    have g0 : J.len≤J.len+(width js+L) := by have := h.2.2.length;grind
    refine ⟨U,?_⟩
    rw [Signal]
    refine ⟨F,fun x => real 0-G x,T,?_,?_,v,e0,e1,rfl,rfl,d⟩
    · apply (p.first.restrict g0).change
      intro x _ _
      apply Bridge.ext <;> simp <;> grind
    apply ((CP.const hc (real 0)).minus (p.second.restrict g0) hc).change
    intro x i k
    rw [h.2.1 x i k,show B*J.σ x^2*B⁻¹=J.σ x^2*(B*B⁻¹) by grind,Field.mul_inv_cancel (by grind)]
    apply Bridge.ext <;> simp <;> grind
#print axioms Fitted.complexSignal
end Optical
