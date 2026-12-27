import BackdropControl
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

structure PairData (F G : Triple R) (T : R → High.Block R) (P : R → YLow.Jet R)
    (K t s : R) : Prop where
  fg : ∀ z,Good F z
  gg : ∀ z,Good G z
  fa : ∀ x,0<x → F.val (real x)=real (T (K⁻¹*x)).S.v
  ga : ∀ x,0<x → G.val (real x)=real (K⁻¹*(P (K⁻¹*x)).v)
  data : ∃ x e y a b c, Mid F s x e y ∧ Mid G s a b c ∧
    ∀ A u, Window t s A u → Controlled (F.atPoint u) A x e y (u-real s) ∧
      Size A 9 b (G.d u) ∧ Size A 9 c (G.dd u)

theorem pairData (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) (hr : 0<r) (w : 1≤K*r)
    (j : 2*(φ₁ r+φ₂ r)=3) (hs : 0≤s) :
    ∃ F G,PairData F G T P K (K*r) s := by
  let v := p₀.path.density
  let κ := kernel hc v
  let α := coeff κ.op (mono 1) 1
  let β := coeff κ.op (mono 0) 1
  obtain ⟨_,_,D⟩ := regPair hc p₀.path.length v
  have p : Short.Taylor.Entire α := D.sin.entire (endpoint zero_le_one)
  have q : Short.Taylor.Entire β := D.cos.entire (endpoint zero_le_one)
  have u := p₀.path.sin hc v
  have r₀ := p₀.offset hc v
  have i := le_of_lt (inv_pos_iff.mpr k)
  have l : Follows α β := tailCoeff hc v 1
  have o : Follows β β := tailCoeff hc v 0
  have f := rayStrong hc p l q.nn i hs u
  have g := rayStrong hc q.offset o.shifted q.nn i hs r₀
  have cap : K⁻¹*K⁻¹*α 2≤(T (K⁻¹*s)).S.v := by
    have y : α 0=1 := by change (1:R)^1=1; grind
    apply normCap (α:=α) k _ y
    · exact le_trans (show 1≤α 0 by rw [y]; exact le_refl _) (u.val.low (mul_nonneg i hs))
    exact ratio (κ:=κ) p₀.solution.1.ceiling.1 zero_le_one (le_refl _)
      (by grind) (by simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind)
  have z (A : R) (u : C R) (h : Window (K*r) s A u) : Guard β K⁻¹ A u :=
    ⟨_,(p₀.path.cos hc v).val _ (by have := magNN (real K⁻¹*u); grind),
      (growth p₀ hc k hr w j h).1⟩
  refine ⟨_,_,rayGood hc p K⁻¹,fun u => (rayGood hc q.offset K⁻¹ u).scal K⁻¹,
    fun _ y => (rayAxis hc p u i (le_of_lt y)).1,?_,_,_,_,_,_,_,f.1,g.1.scal i,?_⟩
  · intro x hx
    change real K⁻¹*(ray hc q.offset K⁻¹).val (real x)=_
    rw [(rayAxis hc q.offset r₀ i (le_of_lt hx)).1]
    apply Bridge.ext <;> simp <;> grind
  intro A a h
  refine ⟨f.control cap w h ?_ (z _ _ h) (z _ _ (h.center w)),g.offset h (z _ _ h) i⟩
  have y := (lift hc p u).bound (real K⁻¹*a)
  rw [magMul,magReal i] at y
  have t := (growth p₀ hc k hr w j h).2
  have b : 1≤(T (K⁻¹*s)).S.v := by
    have l := u.val.low (mul_nonneg i hs)
    change (1:R)^1≤_ at l
    grind
  have d := mul_le_mul_of_nonneg_left b (High.pow_nn (by have := h.budget; grind : 0≤A) 9)
  exact le_trans y (le_trans t (by grind))
#print axioms pairData
end Backdrop
end Prism
