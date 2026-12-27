import CorrectAlgebra
import CorrectContacts
import CorrectParts
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
theorem divide (p : 0<r) (x : R) : ∃ y, r*y=x :=
  ⟨r⁻¹*x,by rw [←Semiring.mul_assoc,Field.mul_inv_cancel (nz p),Semiring.one_mul]⟩

structure Case (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  b : R
  c : R
  k : R
  K : R
  L : R
  M : R
  e : R
  scaled : R
  a : R
  r : R
  D : R
  d : R
  C : R
  ν : R
  w : R
  P : R → Jet R
  X : R → Jet R
  Y : R → Jet R
  U : R → Jet R
  W : R → Jet R
  A : Nat → R
  short : R → R
  long : R → R
  left : Segment short L K
  right : Segment long M K
  m : Solver left
  n : Solver right
  parts : PathParts b c k P X Y U W A
  p : R
  moment : p=m.model.loss 0*m.model.mass⁻¹
  tie : CoMin (raw P X Y U m.model.X n.model.X) a r
  ep : 0<e
  contrast : K*e^8=1
  length : L=e^4*scaled
  gap : A 1 < p
  vp : 0<ν
  dp : 0<d
  size : ν*(1+p*r)≤1
  path : D ≤ Raw.unit b c*((X 0).d-p*(X 0).v)
  gain : d≤ν^2*D
  quad : d≤ν*A 2
  little : d+r*(p-A 1)+Raw.coeff b c k m*p≤ν^2
  cp : 1≤C
  cap : 2≤d*C
  init : Raw.coeff b c k m ≤ C*e^4*d
  wp : 0≤w
  wu : w≤A 2

namespace Case
variable (f : Case R)
theorem normalized : CoMin
    (bill (Raw.T f.b f.c f.P f.X f.m) (Raw.G f.W f.m) (scale f.k⁻¹ f.Y) f.n.Z
      (Raw.coeff f.b f.c f.k f.m)) f.a f.r := by
  apply f.tie.affine (Raw.loadPos f.parts f.m)
    (v:= -(Raw.load f.b f.c f.m*(f.P 0).v + Raw.unit f.b f.c*(f.X 0).v))
  intro r l
  unfold bill num
  rw [Field.div_eq_mul_inv,Raw.algebra f.parts f.m f.n l]
  grind

theorem build (hc : CompleteUnit R) :
    ∃ y J, Picture J f.n.Z (Raw.T f.b f.c f.P f.X f.m)
      (Raw.G f.W f.m) (scale f.k⁻¹ f.Y) f.a f.r y (Raw.coeff f.b f.c f.k f.m) := by
  have g := Raw.shape f.parts f.m rfl f.moment rfl (show 0<f.p-f.A 1 by have := f.gap;grind)
    f.vp f.dp f.size f.path f.gain f.quad f.little
  exact contacts hc g (Raw.tc f.parts f.m) (Raw.gc f.parts f.m)
    f.n.reciprocalCurve (fun _ l => (Raw.axis f.n l).1) (Raw.zero f.parts f.m) f.normalized

theorem ep4 : 0<f.e^4 := by
  have t := mul_pos f.ep f.ep
  have := mul_pos t t
  grind

theorem segment (hc : CompleteUnit R) :
    ∃ s : SegmentCase R, s.e=f.e ∧ s.a=f.a ∧ s.scaled=f.scaled ∧
      s.w=f.w ∧ s.D=f.D ∧ s.C=f.C ∧ s.d=f.d ∧ s.A=f.A ∧
      s.B*(f.b*f.c*f.k⁻¹*s.ell)=1 := by
  obtain ⟨y,J,p⟩ := f.build hc
  obtain ⟨v,ve⟩ := divide f.ep y
  obtain ⟨z,ze⟩ := divide f.ep f.r
  obtain ⟨H,he⟩ := divide f.ep (f.p-f.A 1)
  obtain ⟨B,be⟩ := divide f.ep4 (Raw.coeff f.b f.c f.k f.m)
  obtain ⟨t,tp,te⟩ := DiskProof.positiveRoot hc (lt_of_le_of_lt p.lo p.lt)
  obtain ⟨u,ue⟩ := divide tp f.e
  have vp : 0<v := (mul_lt_mul_iff_of_pos_left f.ep).mp (by rw [ve,Semiring.mul_zero];exact p.yp)
  have bp : 0<B := (mul_lt_mul_iff_of_pos_left f.ep4).mp (by rw [be,Semiring.mul_zero];exact p.bp)
  have hp : 0<H := (mul_lt_mul_iff_of_pos_left f.ep).mp (by rw [he,Semiring.mul_zero];have := f.gap;grind)
  have a : f.b*f.c*(Raw.unit f.b f.c)=1 :=
    Field.mul_inv_cancel (nz (mul_pos f.parts.bp f.parts.cp))
  have e : B*(f.b*f.c*f.k⁻¹*(f.e^4*f.m.model.mass))=1 := by
    rw [show B*(f.b*f.c*f.k⁻¹*(f.e^4*f.m.model.mass))=
      (f.e^4*B)*(f.b*f.c*f.k⁻¹*f.m.model.mass) by grind,be]
    unfold Raw.coeff
    rw [show Raw.unit f.b f.c*f.m.model.mass⁻¹*f.k*(f.b*f.c*f.k⁻¹*f.m.model.mass)=
      (f.b*f.c*Raw.unit f.b f.c)*(f.k*f.k⁻¹)*(f.m.model.mass⁻¹*f.m.model.mass) by grind,
      a,Field.mul_inv_cancel (nz f.parts.kp),Field.inv_mul_cancel (nz (mp f.m))]
    grind
  refine ⟨⟨J,Raw.T f.b f.c f.P f.X f.m,scale f.k⁻¹ f.Y,Raw.G f.W f.m,
    f.K,f.e,H,v,B,f.a,f.r,t,u,z,f.d,f.C,f.ep,hp,vp,bp,tp,by grind,ze.symm,ue,f.contrast,
    f.long,f.M,f.right,f.n,?_,Raw.shiftP f.b f.c f.P f.X f.m,
    scale (Raw.unit f.b f.c) f.X,f.W,normalize f.m.model,f.p,f.ν,f.D,f.w,?_,f.cp,f.cap,?_,
    f.A,f.parts.power,f.parts.gives,f.wp,f.wu,f.short,f.L,f.scaled,f.e^4*f.m.model.mass,
    f.left,f.m,rfl,f.moment,f.length,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e⟩
  · rw [ve,be];exact p
  · intro _
    apply Raw.shape f.parts f.m be f.moment he.symm (mul_pos f.ep hp) f.vp f.dp f.size f.path f.gain f.quad
    rw [he,be];exact f.little
  rw [be];exact f.init
#print axioms segment
end Case
end Correct
