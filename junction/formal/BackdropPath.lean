import BackdropTriple
import BackdropGrowth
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

noncomputable def ray (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (k : R) : Triple R :=
  ⟨fun z => extension hc p (real k*z),
   fun z => real k*extension hc p.derived (real k*z),
   fun z => real (k*k)*extension hc p.derived.derived (real k*z)⟩

theorem derivE (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R) :
    Deriv (extension hc p) u (extension hc p.derived u) := by
  rw [←origin hc p u]
  exact ⟨_,shifted hc p u 0,regular hc p u 3 1,derivative hc p u⟩

theorem rayGood (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (k : R) (u : C R) :
    Good (ray hc p k) u := by
  have d : Deriv (fun z => real k*z) u (real k) := by
    have f := (Deriv.const (u:=u) (real k)).mul Deriv.id
    rw [show real k*real 1+real 0*u=real k by apply Bridge.ext <;> simp <;> grind] at f
    exact f
  refine ⟨(derivE hc p _).comp d,?_,?_⟩
  · have h := (Deriv.const (u:=u) (real k)).mul ((derivE hc p.derived _).comp d)
    rw [show ∀ z w : C R, real k*(real k*z)+real 0*w=real (k*k)*z by
      intros; apply Bridge.ext <;> simp <;> grind] at h
    exact h
  intro n
  have h : Germ n (fun z => real k*z) u := (Germ.const (real k)).mul Germ.id
  exact ⟨(extensionGerm hc p _ n).comp h,(Germ.const _).mul ((extensionGerm hc p.derived _ n).comp h),
    (Germ.const _).mul ((extensionGerm hc p.derived.derived _ n).comp h)⟩

theorem agreesE {F : R → R} (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (h : Represents α F) (hr : 0≤r) : extension hc p (real r)=real (F r) := by
  have a := represents hc p (real r)
  have z : (fun j => real (α j)*Bridge.pow (real r) j)=(fun j => real (term α r j)) := by
    funext j
    rw [realPower]
    unfold term
    apply Bridge.ext <;> simp <;> grind
  rw [z] at a
  exact a.unique (Summed.ofReal (p.pos hr) (h r hr))

theorem rayAxis (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (q : Realizes α U)
    (l : 0≤K) (j : 0≤s) :
    (ray hc p K).val (real s)=real (U (K*s)).v ∧
    (ray hc p K).d (real s)=real (K*(U (K*s)).d) ∧
    (ray hc p K).dd (real s)=real (K*K*(U (K*s)).dd) := by
  unfold ray; dsimp only
  have h := mul_nonneg l j
  rw [show real K*real s=real (K*s) by apply Bridge.ext <;> simp <;> grind,
    agreesE hc p q.val h,agreesE hc p.derived q.grad h,agreesE hc p.derived.derived q.second h]
  exact ⟨rfl,by apply Bridge.ext <;> simp <;> grind,by apply Bridge.ext <;> simp <;> grind⟩

theorem lead (p : Realizes α U) (hr : 0≤r) : α 1≤(U r).d ∧ 2*α 2≤(U r).dd := by
  have a := p.grad.low hr
  have b := p.second.low hr
  simp only [Short.Taylor.delta,Semiring.natCast_succ,Semiring.natCast_zero] at a b
  grind
#print axioms rayGood
end Backdrop
end Prism
