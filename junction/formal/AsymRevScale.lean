import AsymRevTest
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {x t F N T Y : R}
namespace Tests
variable (w : Point R) (s : Scaled R)
def f := s.x*(1/24)+s.m*w.c*(w.J-s.p)
def h := s.x*(1/720)+s.m*w.c*(w.D-w.J*s.p+s.m*4*s.p)
def b := s.x*(1/6)+w.c*w.b*s.m
def d := s.x*(1/120)+w.c*w.b*s.m*(w.A-s.p)
def start := w.c*w.b*s.m*w.A-s.x*(s.n*s.T+s.x/s.n)*s.p
def stop := s.x*f w s+s.n*b w s-s.d*s.d*s.Y
def cap := s.x*f w s+s.n*b w s-s.n*s.m
def down := s.x*h w s+s.m*f w s+s.n*(d w s+s.V)
structure Good (w : Point R) (s : Scaled R) : Prop where
  ps : s.p<w.J
  start : 0<start w s
  stop : stop w s<0
  cap : cap w s<0
  down : down w s<0
end Tests

theorem unscale (e : Witness w H z) (i : z.t=t*z.a)
    (q : Tests.Good w (scaled z t)) : Test w z := by
  obtain ⟨p,u,v,k,j⟩ := q
  have a := e.a
  have n := e.npos
  have b := mul_pos a a
  have c := common a n 1
  rw [Semiring.mul_one] at c
  have f : Tests.f w (scaled z t)=z.a*first w z := by simp only [Tests.f,scaled,first]; grind
  have h : Tests.h w (scaled z t)=z.a*second w z (z.m*z.L*z.p) := by
    simp only [Tests.h,scaled,second,e.L]; grind
  have g : Tests.b w (scaled z t)=z.a*beta w z := by simp only [Tests.b,scaled,beta]; grind
  have d : Tests.d w (scaled z t)=z.a*delta w z := by simp only [Tests.d,scaled,delta]; grind
  simp only [Tests.stop,Tests.cap,Tests.down,g,d,f,h,scaledV a n i] at v k j
  simp only [Tests.start,scaled,c] at u v k j
  refine ⟨p,?_,?_,?_,?_⟩
  · rw [i]
    apply (mul_lt_mul_iff_of_pos_left a).mp; grind
  all_goals apply (mul_lt_mul_iff_of_pos_left b).mp
  all_goals grind

open Asym.C in
theorem stable (hf : 0 < F) (hn : 0 < N) (h : Tests.Good w (profile F N T Y 0)) :
    ∃ δ : R, 0 < δ ∧ ∀ x, 0 < x → x < δ → Tests.Good w (profile F N T Y x) := by
  have cm : C (m F) := X.sq.add (C.const _)
  have cd : C (d N T) := (C.const N).sub ((C.const T).mul X.sq)
  have cn : C (n N T) := X.add cd
  have z : 0 < n N T 0 := by rw [n0]; assumption
  have cp : C (p F) :=
    (((C.const (54*F^2)).add ((C.const (9*F)).mul X.sq)).add X.sq.sq).div
      ((C.const 3).mul cm) (by rw [m0]; grind)
  let s := profile F N T Y
  have cf : C (fun x => Tests.f w (s x)) :=
    (X.mul (C.const _)).add ((cm.mul (C.const w.c)).mul ((C.const w.J).sub cp))
  have ch : C (fun x => Tests.h w (s x)) :=
    (X.mul (C.const _)).add ((cm.mul (C.const w.c)).mul
    (((C.const w.D).sub ((C.const w.J).mul cp)).add ((cm.mul (C.const 4)).mul cp)))
  have cb : C (fun x => Tests.b w (s x)) :=
    (X.mul (C.const _)).add ((C.const (w.c*w.b)).mul cm)
  have cl : C (fun x => Tests.d w (s x)) :=
    (X.mul (C.const _)).add (((C.const (w.c*w.b)).mul cm).mul ((C.const w.A).sub cp))
  have cv : C (fun x => (s x).V) :=
    (X.mul (((cd.mul (C.const T)).add (C.const 1)).sq)).add
      ((((cd.mul ((C.const Y).add ((C.const T).mul X))).add X).sq).div cn z)
  have ca : C (fun x => Tests.start w (s x)) :=
    (((C.const (w.c*w.b)).mul cm).mul (C.const w.A)).sub
      ((X.mul ((cn.mul (C.const T)).add (X.div cn z))).mul cp)
  have ck : C (fun x => Tests.stop w (s x)) :=
    ((X.mul cf).add (cn.mul cb)).sub ((cd.mul cd).mul (C.const Y))
  have cc : C (fun x => Tests.cap w (s x)) := ((X.mul cf).add (cn.mul cb)).sub (cn.mul cm)
  have ct : C (fun x => Tests.down w (s x)) :=
    ((X.mul ch).add (cm.mul cf)).add (cn.mul (cl.add cv))
  obtain ⟨δ,u,l⟩ := (cp.upper h.ps).and ((ca.lower h.start).and ((ck.upper h.stop).and
    ((cc.upper h.cap).and (ct.upper h.down))))
  refine ⟨δ,u,?_⟩
  intro x hx hδ
  obtain ⟨i,o,v,q,r⟩ := l x 0 (by unfold DiskProof.Close; grind) (DiskProof.center u _)
  exact ⟨i,o,v,q,r⟩
#print axioms stable
end Asym.Rev
