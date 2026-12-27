import OpticFloor
import OpticTerminal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
/-- Real and imaginary parts of the terminal, normalized Neumann solution.
No continuity of the speed at interfaces is needed. -/
structure Tail (L : R) (z : C R) (a b c d : R → R) : Prop where
  len : 0≤L
  x : Pr L a c
  y : Pr L b d
  second : ∃ f g, Pr L c f ∧ Pr L d g ∧ ∀ t, 0<t → t<L → ∃ w : R, 0≤w ∧
    f t=w*((z.re^2-z.im^2-1)*a t-2*z.re*z.im*b t) ∧
    g t=w*((z.re^2-z.im^2-1)*b t+2*z.re*z.im*a t)
  start : a 0=1 ∧ b 0=0
  stop : c L=0 ∧ d L=0

variable {A B C D : R → R}
theorem fluxPos (ps : 0<s) (h : 1≤s^2+t^2) (hw : 0≤w)
    {f g : R} (hf : f=w*((s^2-t^2-1)*a-2*s*t*b)) (hg : g=w*((s^2-t^2-1)*b+2*s*t*a)) :
    0≤s*((c*c+a*f)+(d*d+b*g))+t*((c*d+a*g)-(d*c+b*f)) := by
  have e : 0≤a^2+b^2 := by have := sq_nonneg (a:=a);have := sq_nonneg (a:=b);grind
  have u := mul_nonneg (mul_nonneg hw (show 0≤s^2+t^2-1 by grind)) e
  have i := mul_nonneg (le_of_lt ps) (show 0≤c^2+d^2+w*(s^2+t^2-1)*(a^2+b^2) by
    have := sq_nonneg (a:=c);have := sq_nonneg (a:=d);grind)
  rw [hf,hg];grind

theorem Tail.passive (p : Tail L z A B C D) (hc : CompleteUnit R)
    (h : 0<z.re) (l : 1≤mag z) : z.re*C 0+z.im*D 0≤0 := by
  have e := powWeak zero_le_one l 2
  rw [magSq] at e
  obtain ⟨f,g,u,v,q⟩ := p.second
  have a := ((p.x.product u hc).plus (p.y.product v hc) hc).scale hc z.re
  have b := ((p.x.product v hc).minus (p.y.product u hc) hc).scale hc z.im
  have i := riseOpen hc (a.plus b hc) (le_refl 0) p.len (le_refl _) (by
    intro t j k
    obtain ⟨w,lw,m,n⟩ := q t j k
    unfold flux
    have h1 := fluxPos h (t:=z.im) (by grind) lw m n (c:=C t) (d:=D t)
    grind)
  rw [p.start.1,p.start.2,p.stop.1,p.stop.2] at i
  grind

def capLoad (z : Bridge.C R) (x y c d : R) :=
  load z ⟨x-y*c,-y*d⟩
theorem Tail.inside (p : Tail L z A B C D) (hc : CompleteUnit R)
    (h : 0<z.re) (l : 1≤mag z) (i : 0<x) (j : 0≤y) :
    mag (capLoad z x y (C 0) (D 0))<1 := by
  apply loadDisk
  have u := mul_pos h i
  have v := mul_le_mul_of_nonneg_left (p.passive hc h l) j
  unfold dot;dsimp;grind
#print axioms Tail.inside
end Optical
