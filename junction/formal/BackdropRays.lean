import BackdropOuter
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

def scal (v : R) (F : Triple R) : Triple R :=
  ⟨fun z => real v*F.val z,fun z => real v*F.d z,fun z => real v*F.dd z⟩

theorem derivScalar (a : Deriv f u v') (c : C R) :
    Deriv (fun z => c*f z) u (c*v') := by
  have j : Deriv (fun z => c*f z) u (c*v'+real 0*f u) := (Deriv.const c).mul a
  rw [show c*v'+real 0*f u=c*v' by apply Bridge.ext <;> simp <;> grind] at j
  exact j

theorem Good.scal (p : Good F u) (v : R) : Good (scal v F) u := by
  refine ⟨derivScalar p.one _,derivScalar p.two _,?_⟩
  intro n
  obtain ⟨l,m,z⟩ := p.all n
  exact ⟨(Germ.const _).mul l,(Germ.const _).mul m,(Germ.const _).mul z⟩

theorem Mid.scal (p : Mid F s x e y) (h : 0≤v) : Mid (scal v F) s (v*x) (v*e) (v*y) := by
  refine ⟨?_,?_,?_,mul_nonneg h p.a,mul_nonneg h p.b,mul_nonneg h p.c⟩
  all_goals apply Bridge.ext <;> simp [Prism.Backdrop.scal,p.val,p.grad,p.dd] <;> grind

def Strong {α β : Nat → R} {K : R} (F : Triple R) (s x e y k : R) :=
  Mid F s x e y ∧ 0≤k ∧ k≤y ∧
  ∀ (A : R) (u : C R), 2^80≤A → 1+4*mag u≤A^2 →
    (∃ t, High.Sum (term β (2*mag (real K*u))) t ∧ 4*t≤A^9) →
    Size A 9 e (F.d u) ∧ Size A 9 y (F.dd u) ∧
    ∃ v w, Size A 9 k v ∧ Size A 9 k w ∧
      F.d u=real (K*α 1)+u*v ∧ F.val u=real (α 0)+u*real (K*α 1)+u*u*w

theorem rayStrong (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (q : Follows α β) (m : ∀ i,0≤β i)
    (l : 0≤K) (j : 0≤s) (v : Realizes α U) :
    Strong (α:=α) (β:=β) (K:=K) (ray hc p K) s (U (K*s)).v (K*(U (K*s)).d)
      (K*K*(U (K*s)).dd) (K*K*α 2) := by
  obtain ⟨i,r,h⟩ := rayAxis hc p v l j
  have e := mul_nonneg l j
  obtain ⟨_,b,d,o⟩ := v.signs _ e
  have z := mul_nonneg l l
  obtain ⟨j,k⟩ := lead v e
  have a := mul_le_mul_of_nonneg_left j l
  have t := mul_le_mul_of_nonneg_left (show α 2≤(U (K*s)).dd by have := p.nn 2; grind) z
  refine ⟨⟨i,r,h,b,mul_nonneg l d,mul_nonneg z o⟩,mul_nonneg z (p.nn _),t,?_⟩
  rintro A u g _ ⟨t',k',h'⟩
  obtain ⟨a',b',f⟩ := rayBounds hc p q k' m l h'
  exact ⟨a'.weaken (by grind) (le_refl _) a (mul_nonneg l (p.nn _)),
    b'.weaken (by grind) (le_refl _) t (mul_nonneg z (p.nn _)),f⟩
#print axioms rayStrong
end Backdrop
end Prism
