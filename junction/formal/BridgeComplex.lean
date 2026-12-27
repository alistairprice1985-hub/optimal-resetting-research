import BridgeBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

abbrev Map (R : Type) := C R → C R
variable {u v' w' : C R} {f g : Map R}

theorem ext {u v : C R} (e : u.re=v.re) (h : u.im=v.im) : u=v := by
  cases u; cases v; simp only at *; congr 1 <;> assumption

@[simp] theorem addRe (u v : C R) : (u+v).re=u.re+v.re := rfl
@[simp] theorem addIm (u v : C R) : (u+v).im=u.im+v.im := rfl
@[simp] theorem subRe (u v : C R) : (u-v).re=u.re-v.re := rfl
@[simp] theorem subIm (u v : C R) : (u-v).im=u.im-v.im := rfl
@[simp] theorem mulRe (u v : C R) : (u*v).re=u.re*v.re-u.im*v.im := rfl
@[simp] theorem mulIm (u v : C R) : (u*v).im=u.re*v.im+u.im*v.re := rfl
@[simp] theorem realRe (a : R) : (real a).re=a := rfl
@[simp] theorem realIm (a : R) : (real a).im=0 := rfl

def Re (f : Map R) : Plane R := fun a b => (f ⟨a,b⟩).re
def Im (f : Map R) : Plane R := fun a b => (f ⟨a,b⟩).im
def sq (f : Map R) : Plane R := norm (Re f) (Im f)
def shift (f : Map R) (u : C R) : Map R := fun v => f (u+v)
def At (u : C R) (P : C R → Prop) :=
  Near u.re u.im (fun i j => P ⟨i,j⟩)
def Smooth0 (f : Map R) (u : C R) := Cont (Re f) u.re u.im ∧ Cont (Im f) u.re u.im

theorem At.all {P : C R → Prop} (h : ∀ z, P z) : At u P :=
  Near.all (fun _ _ => h _)

theorem At.here {P : C R → Prop} (e : At u P) : P u := Near.at e

theorem At.imp {P Q : C R → Prop} (e : At u P) (h : ∀ v, P v → Q v) : At u Q :=
  Near.imp e (fun _ _ => h _)

theorem At.and {P Q : C R → Prop} (e : At u P) (h : At u Q) :
    At u (fun v => P v ∧ Q v) := Near.and e h

theorem At.open {P : C R → Prop} (e : At u P) : At u (fun v => At v P) :=
  Near.open e

theorem Smooth0.const (c : C R) : Smooth0 (fun _ => c) u :=
  ⟨Cont.const _,Cont.const _⟩

theorem Smooth0.id : Smooth0 (fun z => z) u := ⟨Cont.real,Cont.imag⟩

theorem Smooth0.add (h : Smooth0 f u) (e : Smooth0 g u) :
    Smooth0 (fun z => f z+g z) u := ⟨h.1.add e.1,h.2.add e.2⟩

theorem Smooth0.sub (h : Smooth0 f u) (e : Smooth0 g u) :
    Smooth0 (fun z => f z-g z) u := ⟨h.1.sub e.1,h.2.sub e.2⟩

theorem Smooth0.mul (h : Smooth0 f u) (e : Smooth0 g u) :
    Smooth0 (fun z => f z*g z) u :=
  ⟨(h.1.mul e.1).sub (h.2.mul e.2),(h.1.mul e.2).add (h.2.mul e.1)⟩

theorem Smooth0.squared (h : Smooth0 f u) : Cont (sq f) u.re u.im :=
  h.1.sq.add h.2.sq

theorem Smooth0.localEq (h : Smooth0 f u) (e : At u (fun z => f z=g z)) :
    Smooth0 g u :=
  ⟨h.1.localEq (Near.imp e (fun _ _ t => congrArg C.re t)),
   h.2.localEq (Near.imp e (fun _ _ t => congrArg C.im t))⟩

theorem Smooth0.pull (h : Smooth0 g u) {P : C R → Prop} (p : At (g u) P) :
    At u (fun z => P (g z)) := by
  obtain ⟨d,q,s⟩ := p
  apply ((h.1 d q).and (h.2 d q)).imp
  intro i j l
  exact s _ _ l.1 l.2

theorem Smooth0.comp (h : Smooth0 f (g u)) (e : Smooth0 g u) :
    Smooth0 (fun z => f (g z)) u := by
  constructor
  · intro ε p
    exact e.pull (P:=fun z => Close (f (g u)).re ε (f z).re) (h.1 ε p)
  intro ε p
  exact e.pull (P:=fun z => Close (f (g u)).im ε (f z).im) (h.2 ε p)

#print axioms Smooth0.comp

end Bridge
