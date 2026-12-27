import SpecPin
import SpecOrigin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Spec
structure Space (p : Segment w L K) where
  prev : Test L → Prop
  eigen : p.EigenSpace prev
  rest : Test L
  smooth : ∃ f, Pr L rest.val f
  start : rest.val 0=1
  perp : p.Perp prev rest
  proj : ∀ Y, p.Perp prev Y → p.A rest Y=p.A one Y

variable {p : Segment w L K} (D : Space p)
structure Pick (D : Space p) where
  s : R
  E : Test L
  best : p.Rayleigh D.prev s
  perp : p.Perp D.prev E
  unit : p.A E E=1
  eigen : p.Eigen s E

def initial (p : Segment w L K) : Space p where
  prev := fun _ => False
  eigen := fun _ h => False.elim h
  rest := one
  smooth := ⟨_,Pr.const p.complete 1⟩
  start := rfl
  perp := fun _ h => False.elim h
  proj := fun _ _ => rfl

theorem Space.projection : p.A D.rest one=p.A D.rest D.rest := by
  rw [p.formA.sym D.rest one]
  exact (D.proj _ D.perp).symm

theorem Space.nonzero : 0<p.A D.rest D.rest := by
  obtain ⟨_,k⟩ := D.smooth
  exact p.originA k D.start

theorem Space.choose : Nonempty (Pick D) := by
  obtain ⟨s,ray⟩ := p.chooseRay D.prev
    ⟨_,D.perp,D.nonzero,p.originB D.nonzero D.projection⟩
  obtain ⟨X,x,u,h⟩ := ray.attained D.eigen
  exact ⟨s,X,ray,x,u,h⟩

variable {D} (a : Pick D)
noncomputable def Pick.more : Space p where
  prev := fun Y => D.prev Y ∨ Y=a.E
  eigen := by
    rintro Y (u|rfl)
    · exact D.eigen Y u
    exact ⟨a.s,a.eigen⟩
  rest := add D.rest (-(p.A one a.E)) a.E
  smooth := by
    obtain ⟨_,v⟩ := D.smooth
    exact ⟨_,v.plus ((a.eigen.primitive a.best.pos).scale p.complete _) p.complete⟩
  start := by
    change D.rest.val 0+ -(p.A one a.E)*a.E.val 0=1
    rw [D.start,a.eigen.left a.best.pos]
    grind
  perp := by
    rintro Y (h|rfl)
    · rw [p.addA,D.perp _ h,a.perp _ h]
      grind
    rw [p.addA,D.proj _ a.perp,a.unit]
    grind
  proj := by
    intro Y h
    have y : p.Perp D.prev Y := fun Z z => h _ (Or.inl z)
    rw [p.addA,D.proj Y y,p.formA.sym a.E,h _ (Or.inr rfl)]
    grind

noncomputable def select (D : Space p) : Pick D := Classical.choice D.choose
noncomputable def stage (p : Segment w L K) : Nat → Space p
  | 0 => initial p
  | n+1 => (select (stage p n)).more

#print axioms stage
end Spec

end Short.RI
