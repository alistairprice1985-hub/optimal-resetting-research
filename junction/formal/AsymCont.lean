import AsymProfile
import DiskInv
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {x T Y F N : R}
def C (f : R → R) := DiskProof.Cont (fun x _ => f x) 0 0
namespace C
variable {f g : R → R}
theorem const (v : R) : C (fun _ => v) := DiskProof.Cont.const _
theorem X : C (fun x : R => x) := DiskProof.Cont.real
theorem add (u : C f) (v : C g) : C (fun x => f x+g x) := DiskProof.Cont.add u v
theorem sub (u : C f) (v : C g) : C (fun x => f x-g x) := DiskProof.Cont.sub u v
theorem mul (u : C f) (v : C g) : C (fun x => f x*g x) := DiskProof.Cont.mul u v
theorem sq (u : C f) : C (fun x => (f x)^2) := DiskProof.Cont.sq u
theorem div (u : C f) (v : C g) (h : 0 < g 0) : C (fun x => f x/g x) := by
  simp only [Field.div_eq_mul_inv]
  exact DiskProof.Cont.mul u (DiskProof.Cont.inv v h)
theorem lower (u : C f) (h : x < f 0) : DiskProof.Near 0 0 (fun i _ => x < f i) :=
  DiskProof.Cont.lower u h
theorem upper (u : C f) (h : f 0 < x) : DiskProof.Near 0 0 (fun i _ => f i < x) :=
  DiskProof.Cont.upper u h

theorem stable (hf : 0 < F) (hn : 0 < N) (h : (profile F N T Y 0).Good w) :
    ∃ δ : R, 0 < δ ∧ ∀ x, 0 < x → x < δ → 4*x<1 ∧ x^2 < F ∧ (profile F N T Y x).Good w := by
  have cm : C (m F) := X.sq.add (const _)
  have cd : C (d N T) := (const N).sub ((const T).mul X.sq)
  have cn : C (n N T) := X.add cd
  have z : 0 < n N T 0 := by rw [n0]; assumption
  have cp : C (p F) :=
    (((const (54*F^2)).add ((const (9*F)).mul X.sq)).add X.sq.sq).div
      ((const 3).mul cm) (by rw [m0]; grind)
  let s := profile F N T Y
  have ca : C (fun x => (s x).A) := (X.mul (const _)).add (cm.mul (const _))
  have cb : C (fun x => (s x).B) := (X.mul (const _)).add
    (cm.mul ((const _).add ((cm.mul (const 4)).mul cp)))
  have cq : C (fun x => (s x).Q w) :=
    ((X.mul (const w.J)).add ((const w.b).mul cm)).add
      (X.mul (ca.div ((const w.c).mul cn) (mul_pos w.hc z)))
  have cv : C (fun x => (s x).V) :=
    (X.mul (((cd.mul (const T)).add (const 1)).sq)).add
      ((((cd.mul ((const Y).add ((const T).mul X))).add X).sq).div cn z)
  have cf : C (fun x => (s x).first w) :=
    (((const w.b).mul cm).mul (const w.A)).sub
      ((X.mul ((cn.mul (const T)).add (X.div cn z))).mul cp)
  have cl : C (fun x => (s x).last w) := (((cd.mul cd).mul (const Y)).div cn z).sub cq
  have ct : C (fun x => (s x).bend w) :=
    (((const w.c).mul cn).mul (((const w.b).mul cm).mul cp)).sub
      (((X.mul cb).add (cq.mul ca)).add (((const w.c).mul cn).mul
        (((X.mul (const w.D)).add (((const w.b).mul cm).mul (const w.A))).add cv)))
  have a := ((const (4:R)).mul X).upper (show 4*(0:R)<1 by grind)
  have b := X.sq.upper (show (0:R)^2<F by grind)
  have j := ((const Y).add ((const T).mul X)).upper h.fits
  obtain ⟨δ,u,l⟩ := a.and (b.and ((cp.lower h.sp).and ((cp.upper h.ps).and
    (j.and ((cf.lower h.first).and ((cl.lower h.last).and (ct.lower h.bend)))))))
  refine ⟨δ,u,?_⟩
  intro x hx hδ
  obtain ⟨i,o,v,q,r,t,f,g⟩ := l x 0 (by unfold DiskProof.Close; grind) (DiskProof.center u _)
  exact ⟨i,o,v,q,r,t,f,g⟩
#print axioms stable
end C
end Asym
