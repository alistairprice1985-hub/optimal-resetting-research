import Green
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Green
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type} {r s t h u v w m L K : R}

namespace Arm
variable (p : Arm V R)

theorem crossRate (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p.rho s-p.rho r=-(s-r)*p.B (p.f s) (p.f r) := by
  have a := p.base s hs (p.f r)
  have b := p.base r hr (p.f s)
  rw [p.a.sym (p.f r) (p.f s),p.b.sym (p.f r) (p.f s)] at b
  unfold rho
  grind

theorem crossG (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p.B (p.f s) (p.f r)-p.loss r=-(s-r)*p.B (p.f s) (p.g r) := by
  have n := p.next r hr (p.f s)
  have m := p.next r hr (p.f r)
  have l := p.base s hs (p.g r)
  have j := p.base r hr (p.g r)
  rw [p.a.sym (p.g r) (p.f s),p.b.sym (p.g r) (p.f s),
    p.b.sym (p.f r) (p.f s)] at n
  rw [p.a.sym (p.g r) (p.f r),p.b.sym (p.g r) (p.f r)] at m
  unfold loss
  grind

theorem crossJ (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p.B (p.f s) (p.g r)-p.energy r=-(s-r)*p.B (p.f s) (p.j r) := by
  have n := p.again r hr (p.f s)
  have m := p.again r hr (p.f r)
  have l := p.base s hs (p.j r)
  have j := p.base r hr (p.j r)
  rw [p.a.sym (p.j r) (p.f s),p.b.sym (p.j r) (p.f s),
    p.b.sym (p.g r) (p.f s)] at n
  rw [p.a.sym (p.j r) (p.f r),p.b.sym (p.j r) (p.f r),
    p.b.sym (p.g r) (p.f r)] at m
  unfold energy
  grind

theorem crossSwap (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p.B (p.f r) (p.g s)-p.B (p.f s) (p.g r)=-(s-r)*p.B (p.g s) (p.g r) := by
  have u := p.next r hr (p.g s)
  have v := p.next s hs (p.g r)
  rw [p.a.sym (p.g r) (p.g s),p.b.sym (p.g r) (p.g s)] at u
  grind

theorem expandRho (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p.rho s-p.rho r+(s-r)*p.loss r=(s-r)^2*p.B (p.f s) (p.g r) := by
  rw [p.crossRate hr hs]
  have := congrArg (fun t => (s-r)*t) (p.crossG hr hs)
  try dsimp only at this
  grind

theorem expandLoss (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p.loss s-p.loss r+2*(s-r)*p.energy r=
      (s-r)^2*(2*p.B (p.f s) (p.j r)+p.B (p.g s) (p.g r)) := by
  have a := p.crossG hr hs
  have b := p.crossG hs hr
  rw [p.b.sym (p.f r) (p.f s)] at b
  have c := congrArg (fun t => (s-r)*t) (p.crossJ hr hs)
  have d := congrArg (fun t => (s-r)*t) (p.crossSwap hr hs)
  try dsimp only at c d
  grind

#print axioms expandRho
#print axioms expandLoss
end Arm
end Short.Green
