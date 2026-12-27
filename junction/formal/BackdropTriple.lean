import BridgeCubeGerm
import MeshSelect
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

structure Triple (R : Type) where
  val : Map R
  d : Map R
  dd : Map R

variable {F G : Triple R}
def Triple.atPoint (F : Triple R) (u : C R) : J2 R := ⟨F.val u,F.d u,F.dd u⟩

structure Good (F : Triple R) (u : C R) : Prop where
  one : Deriv F.val u (F.d u)
  two : Deriv F.d u (F.dd u)
  all : ∀ n,Germ n F.val u ∧ Germ n F.d u ∧ Germ n F.dd u

def plus (F G : Triple R) : Triple R := ⟨fun z => F.val z+G.val z,
  fun z => F.d z+G.d z,fun z => F.dd z+G.dd z⟩
def prod (F G : Triple R) : Triple R := ⟨fun z => F.val z*G.val z,
  fun z => F.val z*G.d z+F.d z*G.val z,
  fun z => F.val z*G.dd z+F.d z*G.d z+(F.d z*G.d z+F.dd z*G.val z)⟩
def fix (c : C R) : Triple R := ⟨fun _ => c,fun _ => real 0,fun _ => real 0⟩

theorem Good.plus (p : Good F u) (q : Good G u) : Good (plus F G) u := by
  refine ⟨p.one.add q.one,p.two.add q.two,?_⟩
  intro n
  obtain ⟨x,y,z⟩ := p.all n
  obtain ⟨a,b,c⟩ := q.all n
  exact ⟨x.add a,y.add b,z.add c⟩

theorem Good.prod (p : Good F u) (q : Good G u) : Good (prod F G) u := by
  refine ⟨p.one.mul q.one,(p.one.mul q.two).add (p.two.mul q.one),?_⟩
  intro n
  obtain ⟨x,y,z⟩ := p.all n
  obtain ⟨a,b,c⟩ := q.all n
  exact ⟨x.mul a,(x.mul b).add (y.mul a),((x.mul c).add (y.mul b)).add ((y.mul b).add (z.mul a))⟩

theorem goodFix (c : C R) (z : C R) : Good (fix c) z :=
  ⟨Deriv.const _,Deriv.const _,fun _ => ⟨Germ.const _,Germ.const _,Germ.const _⟩⟩

def op (F G : Triple R) : Map R := fun z => F.val z*G.dd z+real 2*F.d z*G.d z

theorem Good.op (p : Good F u) (q : Good G u) (n : Nat) : Germ n (op F G) u := by
  obtain ⟨x,y,_⟩ := p.all n
  obtain ⟨_,b,c⟩ := q.all n
  exact (x.mul c).add (((Germ.const _).mul y).mul b)

theorem agrees {J L : R → R} (a : ∀ x,0<x → Deriv f (real x) (g (real x)))
    (h : ∀ x,0<x → f (real x)=real (J x)) (d : Moments.Der J L) (ht : 0<t) :
    g (real t)=real (L t) := by
  obtain ⟨p,q⟩ := realRestriction a
  apply Bridge.ext
  · exact p.unique d (fun x i => by rw [h x i]; rfl) ht
  exact q.unique (Moments.Der.const 0) (fun x i => by rw [h x i]; rfl) ht

theorem realOp {J L : Table R} (a : ∀ x,0<x → Good F (real x))
    (b : ∀ x,0<x → Good G (real x))
    (p : ∀ x,0<x → F.val (real x)=real (J 0 x)) (q : ∀ x,0<x → G.val (real x)=real (L 0 x))
    (j : Ladder J 2) (l : Ladder L 2) (ht : 0<t) :
    op F G (real t)=real (Witness.operator J L t) := by
  have e : F.d (real t)=real (-(J 1 t)) :=
    agrees (fun _ h => (a _ h).one) p (curveJet j).first ht
  have d : ∀ x,0<x → G.d (real x)=real (-(L 1 x)) :=
    fun _ k => agrees (fun _ h => (b _ h).one) q (curveJet l).first k
  have v : G.dd (real t)=real (2*L 2 t) :=
    agrees (fun _ h => (b _ h).two) d (curveJet l).second ht
  unfold op Witness.operator
  rw [p _ ht,d _ ht,e,v]
  apply Bridge.ext <;> simp <;> grind
#print axioms realOp
end Backdrop
end Prism
