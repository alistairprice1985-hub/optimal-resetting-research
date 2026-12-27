import SwitchSpan
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}


def Supports (κ : R) (as : List R) (f : R → R) :=
  ∃ g, Span κ as g ∧ ∀ r, 0≤r → (r+κ)*g r = (f r-f (-κ))*prod as r

theorem Supports.move {f : R → R} (h : Supports κ as f) (k : 0<κ) (v : Faster κ (a::as)) :
    Supports κ (a::as) f := by
  obtain ⟨g,b,e⟩ := h
  refine ⟨_,b.move k v,?_⟩
  intro r l; rw [prod]; have := congrArg (·*(1+a⁻¹*r)) (e r l); grind

theorem monoFactor (k : 0<κ) (v : κ<τ) :
    Supports κ [τ] (lost τ H) := by
  have l := lt_trans k v
  have b := Span.prod k (as:=[]) (a:=τ) (by intro x m; simp at m; rwa [m])
  refine ⟨_,b.scale (H/(τ-κ)),?_⟩
  intro r m
  have p : 0<τ-κ := by grind
  have a : lost τ H r*(1+τ⁻¹*r)=H*τ⁻¹*r := by
    have e : lost τ H r*(r+τ)=H*r := denom (by grind)
    have := congrArg (·*τ⁻¹) e
    have := congrArg (·*lost τ H r) (invId l)
    grind
  have d : lost τ H (-κ)*(τ-κ)=H*(-κ) := by
    rw [show τ-κ= -κ+τ by grind]; exact denom (by grind)
  have i : H/(τ-κ)*(τ-κ)=H := denom p
  simp only [prod]
  apply cancelR p
  have := congrArg (·*(r+κ)) i
  have := congrArg (·*(1+τ⁻¹*r)) d
  have := congrArg (·*(τ-κ)) a
  have := congrArg (·*(H*r)) (invId l)
  grind

theorem normBump (p : 0<a) (q : 0<r+a) (m : R) :
    m*r*r/((r+a)*(r+a))*((1+a⁻¹*r)*(1+a⁻¹*r)) = m*a⁻¹*a⁻¹*r*r := by
  have e : m*r*r/((r+a)*(r+a))*((r+a)*(r+a))=m*r*r := denom (mul_pos q q)
  rw [show 1+a⁻¹*r=a⁻¹*(r+a) by have := invId p; grind]
  have := congrArg (·*(a⁻¹*a⁻¹)) e; grind

theorem pairFactor (k : 0<κ) (v : Faster κ (j.a::j.a::as)) :
    Supports κ (j.a::j.a::as) (bump j) := by
  have l := v j.a (by simp)
  have p := lt_trans k l
  let a := j.a
  let h := bump j (-κ)
  let m := j.mass
  let x := (m-h)*a⁻¹*a⁻¹
  let y := -(2*h*a⁻¹)-κ*x
  have e : h*((1+a⁻¹*(-κ))*(1+a⁻¹*(-κ)))=m*a⁻¹*a⁻¹*(-κ)*(-κ) :=
    normBump p (by grind) _
  have c : κ*y= -h := by unfold y x; grind
  refine ⟨_,Span.affine k v x y,?_⟩
  intro r m0
  have q : bump j r*((1+a⁻¹*r)*(1+a⁻¹*r))=m*a⁻¹*a⁻¹*r*r :=
    normBump p (by grind) _
  have t : (r+κ)*(x*r+y)=(bump j r-h)*((1+a⁻¹*r)*(1+a⁻¹*r)) := by
    have z : y+κ*x= -(2*h*a⁻¹) := by unfold y; grind
    have := congrArg (·*r) z
    have := congrArg (·*(r*r)) (show x=(m-h)*a⁻¹*a⁻¹ by rfl)
    grind
  rw [prod,prod]
  have := congrArg (·*prod as r) t
  unfold a h at *; grind

#print axioms pairFactor
end Path
end Switch.Design
