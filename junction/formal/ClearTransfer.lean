import ClearCos
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


structure Hyper (E : R → R) (z L : R) (M : Arbor.Matrix R) : Prop where
  u : M.C=C E z L
  v : z*M.S=S E z L
  w : M.E=z*S E z L
  d : M.D=C E z L
  ld : Arbor.load M*C E z L=z*S E z L

theorem hyper (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (hz : 0<z)
    (p : Arbor.Basis L (z^2) (fun _ => 1) M) : Hyper E z L M := by
  obtain ⟨A,B,h,a,b,c,d⟩ := p.first
  obtain ⟨U,V,l,u,v,i,j⟩ := p.second
  have s := evaluate hc e hz p.len h
  have t := evaluate hc e hz p.len l
  rw [a,b,c,d] at s
  rw [u,v,i,j] at t
  have q : M.C=C E z L := le_antisymm ((mul_le_mul_iff_of_pos_left hz).mp (by grind)) ((mul_le_mul_iff_of_pos_left hz).mp (by grind))
  have r : M.D=C E z L := by grind
  refine ⟨q,by grind,by grind,r,?_⟩
  unfold Arbor.load
  rw [←r,Semiring.mul_assoc,Field.inv_mul_cancel (by have := p.signs.2.2.2; grind)]
  grind

variable {u v j k₁ : Arbor.Matrix R}

theorem distributive (a b c : R) : (a+b)*c=a*c+b*c := by grind

theorem transfer (e : Switch.BM.Exponential E) (w : b+c=1)
    (a : Hyper E z c u) (h : Hyper E z b v) (d : Hyper E z x j) (g : Hyper E z y k₁) :
    Arbor.factor u v j k₁ * (C E z x*C E z y) =
      C E z (x+1)*C E z y+S E z y*C E z (x+b)*S E z c := by
  have r := d.ld
  have t := g.ld
  have q := sym e z x b
  have n : (v.D+v.S*Arbor.load j)*C E z x=C E z (x+b) := by
    rw [distributive,Semiring.mul_assoc,r,h.d,q.1,show v.S*(z*S E z x)=S E z x*(z*v.S) by grind,h.v]
    grind
  have m : (v.E+v.C*Arbor.load j)*C E z x=z*S E z (x+b) := by
    rw [distributive,Semiring.mul_assoc,r,h.w,h.u,q.2]; grind
  have s := (sym e z (x+b) c).1
  rw [show x+b+c=x+1 by grind] at s
  let F := v.D+v.S*Arbor.load j
  let G := v.E+v.C*Arbor.load j
  change (u.D*F+u.S*(G+Arbor.load k₁*F))*(C E z x*C E z y)=_
  rw [show (u.D*F+u.S*(G+Arbor.load k₁*F))*(C E z x*C E z y) =
    u.D*(F*C E z x)*C E z y+u.S*(G*C E z x)*C E z y+
    u.S*(Arbor.load k₁*C E z y)*(F*C E z x) by grind]
  unfold F G
  rw [n,m,t,a.d,s]
  have := a.v
  grind

def top (E : R → R) (z a d p : R) :=
  3*C E z (a+1)+C E z (d+1)+C E z (d+p)-C E z (a+p)
def bot (E : R → R) (z a d : R) := 2*(C E z a+C E z d)

theorem expand (e : Switch.BM.Exponential E) (w : b+c=1) (z x y : R) :
    4*(C E z (x+1)*C E z y+S E z y*C E z (x+b)*S E z c) =
      top E z (x+y) (x-y) (2*b-1) := by
  have f := (doubleC e z (x+1) y).1
  have g := (doubleC e z y c).2
  have h := (doubleC e z (x+b) (y+c)).1
  have k := (doubleC e z (x+b) (y-c)).1
  rw [show x+1+y=x+y+1 by grind,show x+1-y=x-y+1 by grind] at f
  rw [show x+b+(y+c)=x+y+1 by grind,show x+b-(y+c)=x-y+(2*b-1) by grind] at h
  rw [show x+b+(y-c)=x+y+(2*b-1) by grind,show x+b-(y-c)=x-y+1 by grind] at k
  have := congrArg (fun j => 2*C E z (x+b)*j) g
  unfold top; grind

theorem ratio (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (hz : 0<z)
    (w : b+c=1) (h : Arbor.Four c b x y (z^2)
      (Arbor.oriented b c (fun _ => 1) (fun _ => 1) (fun _ => 1)) u v j k₁)
    (f : 1+z^2*m=Arbor.factor u v j k₁) :
    top E z (x+y) (x-y) (2*b-1)=(1+z^2*m)*bot E z (x+y) (x-y) := by
  have l := transfer e w (hyper hc e hz h.trunk) (hyper hc e hz h.bridge)
    (hyper hc e hz h.back) (hyper hc e hz h.side)
  rw [←f] at l
  rw [←expand e w,←l,bot,←(doubleC e z x y).1]
  grind
end Clear

