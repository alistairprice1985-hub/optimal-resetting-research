import SwitchLaunch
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


def Expansion (as : List R) (F : FieldFn R) :=
  ∃ a b : FieldFn R, Reg a ∧ Reg b ∧ ∀ t X r, 0≤r →
    F t X r=a t X r*prod as r ∧ F t X r-F 0 X r=t*t*b t X r*prod as r

theorem Expansion.fixed (x : R) : Expansion [] (fun _ _ _ => x) := by
  refine ⟨_,_,Reg.fixed x,Reg.fixed 0,?_⟩
  intros; rw [prod]; grind

theorem Expansion.change (v : Expansion as F) (q : ∀ t X r, 0≤r → F t X r=G t X r) :
    Expansion as G := by
  obtain ⟨a,b,h,k,e⟩ := v
  refine ⟨a,b,h,k,?_⟩
  intro t X r m; rw [←q t X r m,←q 0 X r m]; exact e _ _ _ m

theorem Expansion.add (v : Expansion as F) (p : Expansion as G) :
    Expansion as (fun t X r => F t X r+G t X r) := by
  obtain ⟨a,b,h,k,e⟩ := v
  obtain ⟨c,d,l,m,f⟩ := p
  refine ⟨_,_,h.add l,k.add m,?_⟩
  intro t X r q
  have := e t X r q; have := f t X r q; grind

theorem Expansion.sub (v : Expansion as F) (p : Expansion as G) :
    Expansion as (fun t X r => F t X r-G t X r) := by
  obtain ⟨a,b,h,k,e⟩ := v
  obtain ⟨c,d,l,m,f⟩ := p
  refine ⟨_,_,h.sub l,k.sub m,?_⟩
  intro t X r q
  have := e t X r q; have := f t X r q; grind

theorem Expansion.scale {f : (Nat → R) → R → R} (v : Expansion as F)
    (u : Reg (fun _ X r => f X r)) :
    Expansion as (fun t X r => f X r*F t X r) := by
  obtain ⟨a,b,h,k,e⟩ := v
  refine ⟨_,_,u.mul h,u.mul k,?_⟩
  intro t X r q
  have := congrArg (·*f X r) (e t X r q).1
  have := congrArg (·*f X r) (e t X r q).2
  grind

theorem Expansion.squared (v : Expansion as F) :
    Expansion as (fun t X r => t*t*F t X r) := by
  obtain ⟨a,b,h,k,e⟩ := v
  refine ⟨_,_,(Reg.rate.mul Reg.rate).mul h,h,?_⟩
  intro t X r q; dsimp only; rw [(e t X r q).1]; grind

theorem Expansion.next (v : Expansion as F) (x : R) :
    Expansion (x::as) (fun t X r => (1+x⁻¹*r)*F t X r) := by
  obtain ⟨a,b,h,k,e⟩ := v
  refine ⟨_,_,h,k,?_⟩
  intro t X r q
  have := congrArg (·*(1+x⁻¹*r)) (e t X r q).1
  have := congrArg (·*(1+x⁻¹*r)) (e t X r q).2
  rw [prod]; grind

theorem Expansion.grow (v : Expansion as F) (p : 0<a) :
    Expansion (a::as) F := by
  obtain ⟨x,y,h,k,e⟩ := v
  have b (r : R) (l : 0≤r) : 1≤1+a⁻¹*r := by
    have := mul_nonneg (le_of_lt (inv_pos_iff.mpr p)) l; grind
  have z : Reg (R:=R) (fun _ _ r => 1/(1+a⁻¹*r)) :=
    Reg.scalar _ (show (0:R)<2 by grind) (fun r l => invBox (by have := b r l; grind))
  refine ⟨_,_,h.mul z,k.mul z,?_⟩
  intro t X r q
  have g : 1/(1+a⁻¹*r)*(1+a⁻¹*r)=1 := denom (by have := b r q; grind)
  have := congrArg (·*(x t X r*prod as r)) g
  have := congrArg (·*(t*t*y t X r*prod as r)) g
  have := e t X r q
  rw [prod]; grind

theorem Expansion.growR (v : Expansion as F) (p : 0<a) :
    Expansion (a::as) (fun t X r => r*F t X r) := by
  have s := ((v.next a).sub (v.grow p)).scale (f:=fun _ _ => a) (Reg.fixed _)
  apply s.change
  intro t X r _
  have := congrArg (·*(r*F t X r)) (invId p)
  grind

theorem Expansion.constant (v : Pos as) (x : R) : Expansion as (fun _ _ _ => x) := by
  induction as with
  | nil => exact .fixed x
  | cons a as ih => exact (ih (fun i m => v _ (by simp [m]))).grow (v a (by simp))

theorem expQ (κ : R) (v : Pos as) :
    Expansion as (fun t _ r => Q t r (full κ as)) ∧
    Expansion as (fun t _ r => Q t r (full κ as).tail) := by
  induction as with
  | nil =>
    constructor
    · apply (Expansion.fixed κ⁻¹).change
      intros; simp only [full,List.nil_append,Q,List.tail_nil]; grind
    apply (Expansion.fixed (0:R)).change; intros; simp [full,Q]
  | cons a as ih =>
    have ap := v a (by simp)
    obtain ⟨f,g⟩ := ih (fun i l => v _ (by simp [l]))
    rw [fullStep,List.tail_cons]
    refine ⟨?_,f.grow ap⟩
    apply (((f.next a).add (.constant v a⁻¹)).add ((f.sub g).squared.grow ap)).change
    intros; dsimp only; rw [Q.eq_2]

#print axioms expQ
end Path
end Switch.Design
