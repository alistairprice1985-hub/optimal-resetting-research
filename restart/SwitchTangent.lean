import SwitchFactor
import SwitchRobust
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


def scales (z : Bool) (τ : R) : List (Site R) → List R
 | [] => if z then [τ] else []
 | j::xs => j.a::j.a::scales z τ xs

theorem count (z : Bool) (τ : R) (xs : List (Site R)) :
    (full κ (scales z τ xs)).length=2*xs.length+1+z.toNat := by
  unfold full; rw [List.length_append]
  induction xs with
  | nil => cases z <;> simp [scales]
  | cons j xs ih => simp only [scales,List.length_cons] at *; omega

theorem faster (z : Bool) (v : κ<τ) (h : ∀ i∈xs, τ<i.a) : Faster κ (scales z τ xs) := by
  induction xs with
  | nil => cases z <;> simp [Faster,scales,v]
  | cons i xs ih =>
    have := ih (fun j m => h j (by simp [m]))
    intro x l
    simp [scales] at l
    rcases l with rfl|l
    · exact lt_trans v (h i (by simp))
    exact this _ l

theorem supported (k : 0<κ) (v : κ<τ) (z : Bool) (h : ∀ i∈xs, τ<i.a)
    (e : z=false → H=0) :
    Supports κ (scales z τ xs) (lost τ H) ∧
      ∀ j∈xs, Supports κ (scales z τ xs) (bump j) := by
  induction xs with
  | nil =>
    refine ⟨?_,by simp⟩
    cases z with
    | true => exact monoFactor k v
    | false =>
      rw [e rfl]
      refine ⟨_,Span.zero _ _,?_⟩
      intro r _; unfold lost; simp only [Field.div_eq_mul_inv]; grind
  | cons i xs ih =>
    obtain ⟨b,t⟩ := ih (fun j m => h _ (by simp [m]))
    have f := faster z v h; rw [scales] at f
    have g : Faster κ (i.a::scales z τ xs) := fun _ m => f _ (by simp [m])
    rw [scales]
    refine ⟨(b.move k g).move k f,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact pairFactor k f
    exact ((t j m).move k g).move k f

abbrev Law (R : Type) := (Nat → R) → Nat → R
def Smooth (q : Law R) := ∀ i, Reg (fun _ X _ => q X i)

def Tangent (κ : R) (as : List R) (f : (Nat → R) → R → R) :=
  ∃ q : Law R, Smooth q ∧ ∀ X,
    total (ks (full κ as).length) (q X)=0 ∧ ∀ r, 0≤r →
    (r+κ)*combine (full κ as) (q X) (Q 0 r)=(f X r-f X (-κ))*prod as r

theorem Supports.scale {f : R → R} {a : (Nat → R) → R}
    (v : Supports κ as f) (b : Reg (fun _ X _ => a X)) :
    Tangent κ as (fun X r => a X*f r) := by
  obtain ⟨g,⟨q,m,e⟩,h⟩ := v
  refine ⟨fun X i => a X*q i,fun i => b.mul (.fixed _),?_⟩
  intro X
  refine ⟨?_,?_⟩
  · rw [FirstStep.scale,m]; grind
  intro r l
  rw [combineScale,e]
  have := congrArg (·*a X) (h r l); grind

theorem Tangent.add {f g : (Nat → R) → R → R}
    (u : Tangent κ as f) (v : Tangent κ as g) :
    Tangent κ as (fun X r => f X r+g X r) := by
  obtain ⟨p,a,b⟩ := u
  obtain ⟨q,c,d⟩ := v
  refine ⟨fun X i => p X i+q X i,fun i => (a i).add (c i),?_⟩
  intro X
  refine ⟨?_,?_⟩
  · rw [plus,(b X).1,(d X).1]; grind
  intro r l
  rw [combineAdd]
  have := (b X).2 r l; have := (d X).2 r l; grind

theorem tangents (k : 0<κ) (v : κ<τ) (z : Bool) (h : ∀ i∈xs, τ<i.a)
    (e : z=false → H=0) : Tangent κ (scales z τ xs) (peak xs τ H) := by
  obtain ⟨b,t⟩ := supported k v z h e
  have q : Tangent κ (scales z τ xs) (fun _ => lost τ H) := by
    have a := b.scale (a:=fun _ => 1) (.fixed 1)
    simpa only [Semiring.one_mul] using a
  apply q.add
  suffices ∀ ys : List (Site R), (∀ j∈ys, Supports κ (scales z τ xs) (bump j)) →
      Tangent κ (scales z τ xs) (wave ys) from this _ t
  intro ys
  induction ys with
  | nil =>
    intro _
    refine ⟨fun _ _ => 0,fun _ => .fixed 0,fun X => ⟨vanish _ _ (by simp),?_⟩⟩
    intro r _; unfold combine wave; rw [vanish _ _ (by intros; grind),total,total]; grind
  | cons i ys ih =>
    intro a
    have p : Reg (fun _ X _ => θ X i) :=
      (Reg.fixed 3).add ((Reg.fixed 2).mul (.coord i.id))
    exact ((a i (by simp)).scale (a:=fun X => θ X i) p).add (ih (fun j m => a _ (by simp [m])))

#print axioms tangents
end Path
end Switch.Design
