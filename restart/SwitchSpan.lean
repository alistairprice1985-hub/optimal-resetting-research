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


def Span (κ : R) (as : List R) (f : R → R) :=
  ∃ q, total (ks (full κ as).length) q=0 ∧ ∀ r,
    combine (full κ as) q (Q 0 r)=f r
variable {f g : R → R}

theorem Span.zero (κ : R) (as : List R) : Span κ as (fun _ => 0) :=
  ⟨fun _ => 0,vanish _ _ (by simp),fun _ => vanish _ _ (by intros; grind)⟩

theorem Span.scale (v : Span κ as f) (c : R) : Span κ as (fun r => c*f r) := by
  obtain ⟨q,m,s⟩ := v
  refine ⟨fun i => c*q i,?_,?_⟩
  · rw [FirstStep.scale,m]; grind
  intro r; rw [combineScale,s]

theorem Span.add (v : Span κ as f) (b : Span κ as g) : Span κ as (fun r => f r+g r) := by
  obtain ⟨p,m,s⟩ := v
  obtain ⟨q,n,w⟩ := b
  refine ⟨fun i => p i+q i,?_,?_⟩
  · rw [plus,m,n]; grind
  intro r; rw [combineAdd,s,w]

theorem Span.extend (v : Span κ as f) (a : R) : Span κ (a::as) f := by
  obtain ⟨q,m,s⟩ := v
  refine ⟨push 0 q,?_,?_⟩
  · rw [fullStep,List.length_cons,tot]; simp only [push,m]; grind
  intro r; rw [fullStep,combineStep]; simp only [push,s]; grind

theorem Span.timesR (v : Span κ as f) (k : 0<κ) (l : Faster κ (a::as)) :
    Span κ (a::as) (fun r => r*f r) := by
  obtain ⟨p,m,s⟩ := v
  have b := ((l.positive k).fullList k)
  rw [fullStep] at b
  obtain ⟨q,e,w⟩ := liftQ b p
  refine ⟨q,e,?_⟩
  intro r; rw [fullStep,w,m,s]; grind

theorem Span.move (v : Span κ as f) (k : 0<κ) (l : Faster κ (a::as)) :
    Span κ (a::as) (fun r => (1+a⁻¹*r)*f r) := by
  have b := (v.extend a).add ((v.timesR k l).scale a⁻¹)
  rw [show (fun r => (1+a⁻¹*r)*f r)=(fun r => f r+a⁻¹*(r*f r)) by funext; grind]
  exact b

theorem Span.prod (k : 0<κ) (l : Faster κ (a::as)) :
    Span κ (a::as) (Path.prod as) := by
  obtain ⟨p,b,s⟩ := baseline k (as:=as) (fun _ m => l _ (by simp [m]))
  have v := ((l.positive k).fullList k)
  rw [fullStep] at v
  obtain ⟨q,e,w⟩ := liftQ v p
  refine ⟨q,e,?_⟩
  intro r; rw [fullStep,w,b.2]; exact baseNumerator k (s r)

theorem Span.affine (k : 0<κ) (l : Faster κ (a::a::as)) (x y : R) :
    Span κ (a::a::as) (fun r => (x*r+y)*Path.prod as r) := by
  have s := Span.prod k (a:=a) (as:=as) (fun _ m => l _ (by simp [m]))
  have b := ((s.timesR k l).scale x).add ((s.extend a).scale y)
  rw [show (fun r => (x*r+y)*Path.prod as r)=(fun r => x*(r*Path.prod as r)+y*Path.prod as r) by
    funext; grind]
  exact b

#print axioms Span.affine
end Path
end Switch.Design
