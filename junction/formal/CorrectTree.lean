import CorrectLens
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
/-- If front is true the shorter reflector lies behind the start.
The other orientation exchanges the two spatial inputs. -/
structure Tree (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  front : Bool
  b : R
  c : R
  K : R
  L : R
  M : R
  e : R
  scaled : R
  a : R
  r : R
  density : R → R
  short : R → R
  long : R → R
  mean : R → R
  bp : 0<b
  cp : 0<c
  split : b+c=1
  path : Density 1 density
  left : Segment short L K
  right : Segment long M K
  spatial : ∀ t, 0≤t → if front then Mean density short long b c L M t (mean t)
    else Mean density long short b c M L t (mean t)
  tie : CoMin mean a r
  ep : 0<e
  contrast : K*e^8=1
  length : L=e^4*scaled

structure View (f : Tree R) where
  k : R
  P : R → Jet R
  X : R → Jet R
  Y : R → Jet R
  U : R → Jet R
  W : R → Jet R
  A : Nat → R
  m : Solver f.left
  n : Solver f.right
  lens : Lens f.b f.c P X Y U W A k
  tie : CoMin (raw P X Y U m.model.X n.model.X) f.a f.r

theorem CoMin.change {p q : R → R} {a b : R} (m : CoMin p a b)
    (i : ∀ t, 0≤t → p t=q t) : CoMin q a b :=
  m.affine (v:=0) zero_lt_one (fun x l => by rw [i x l];grind)

theorem Tree.view (f : Tree R) (hc : CompleteUnit R) : Nonempty (View f) := by
  obtain ⟨N,S,O,H,P,X,Y,U,p,z⟩ := regPath hc f.path (le_of_lt f.bp) f.cp f.split
  obtain ⟨W,A,u,v⟩ := inspect hc f.path f.bp f.cp f.split p z
  obtain ⟨m⟩ := solverExists f.left
  obtain ⟨n⟩ := solverExists f.right
  by_cases h : f.front=true
  · refine ⟨⟨f.c,P,X,Y,U,W,A,m,n,u,f.tie.change ?_⟩⟩
    intro t l
    have j := f.spatial t l
    rw [if_pos h] at j
    exact Short.RI.only hc f.path f.left f.right (le_of_lt f.bp) f.cp f.split l j
      (solution m n hc (le_of_lt f.bp) f.cp f.split p z l)
  refine ⟨⟨1,P,Y,X,U,W,A,m,n,v,f.tie.change ?_⟩⟩
  intro t l
  have j := f.spatial t l
  rw [if_neg h] at j
  have e := Short.RI.only hc f.path f.right f.left (le_of_lt f.bp) f.cp f.split l j
    (solution n m hc (le_of_lt f.bp) f.cp f.split p z l)
  unfold raw val profile
  rw [←Short.swap]
  exact e

namespace View
variable {f : Tree R} (a : View f)
noncomputable def p := a.m.model.loss 0*a.m.model.mass⁻¹
noncomputable def ell := f.e^4*a.m.model.mass
def eta := f.b*f.c*a.k⁻¹

theorem gap (hc : CompleteUnit R) : a.A 1 < a.p := by
  have h := a.lens
  have l := h.slope
  have := mul_pos f.bp (mul_pos f.bp f.cp)
  exact Raw.gap h.part a.m a.n hc h.uf (by grind) h.other a.tie

include a
theorem early (hc : CompleteUnit R) : f.r < 384 := by
  have h := a.lens
  by_cases j : 384 ≤ f.r
  · have k := h.part
    have u := fastScale (mul_pos f.bp f.cp) k.gives.curve h.uf.toCurve k.norm
      (fast hc k.gives (by have := h.wm;have := k.one;grind))
    have g := anchor hc a.m a.n k.pp k.xp k.yp h.uf h.xf h.yf u j
    have cv := k.pp.toCurve.mean k.xp.toCurve k.yp.toCurve h.uf.toCurve a.m.model.smooth a.n.model.smooth
    have l : 0<f.r := lt_of_le_of_lt f.tie.1 f.tie.2.1
    have e := (cv.diff.well (x:=f.r)
      ⟨le_of_lt l,1,zero_lt_one,fun x i _ _ => a.tie.2.2.2 x i⟩).2 l
    grind
  grind
#print axioms Tree.view
#print axioms gap
#print axioms early
end View
end Correct
