import CorrectGeometry
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Budget (ν d C w : R) : Prop where
  vp : 0 < ν
  dp : 0 < d
  cp : 1 ≤ C
  wp : 0 ≤ w
  val : 400*ν=1
  gain : 720*d=ν^2
  cap : C*d=32
  term : 360*w=1

theorem budget (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    ∃ ν d C w : R, Budget ν d C w := by
  obtain ⟨ν,i⟩ := divide (show (0:R)<400 by grind) 1
  obtain ⟨d,j⟩ := divide (show (0:R)<720 by grind) (ν^2)
  have v : 0<ν := by grind
  have p : 0<d := by have := mul_pos v v;grind
  obtain ⟨C,e⟩ := divide p 32
  obtain ⟨w,g⟩ := divide (show (0:R)<360 by grind) 1
  have t : d<1 := by
    have := mul_nonneg (le_of_lt v) (show 0≤1-ν by grind)
    grind
  exact ⟨ν,d,C,w,v,p,(mul_le_mul_iff_of_pos_left p).mp (by grind),by grind,i,j,by grind,g⟩
namespace View
variable {f : Tree R} (a : View f)
variable {ν d C w D : R}
def Ready (a : View f) (d D : R) :=
  1 ≤ 8*(f.b*f.c) ∧ 1 ≤ 4*a.ell ∧ a.p ≤ 1 ∧ f.e^4 ≤ d ∧
  a.p-a.A 1 ≤ d ∧ 1 ≤ 12*D ∧ 3*D=f.b-24*(a.p-a.A 1)

theorem smallCoeff (p : 1≤8*(f.b*f.c)) (j : 1 ≤ 4*a.ell) :
    Raw.coeff f.b f.c a.k a.m ≤ 32*f.e^4 := by
  have n := a.etaBounds.1
  have v := YLow.product zero_le_one zero_le_one (show 1≤8*a.eta by grind) j
  have q := a.norm
  have b : 0 < Raw.coeff f.b f.c a.k a.m := mul_pos (Raw.loadPos a.lens.part a.m) a.lens.part.kp
  have := mul_le_mul_of_nonneg_left v (le_of_lt b)
  grind

theorem makeCase (hc : CompleteUnit R) (g : Budget ν d C w) (h : a.Ready d D) :
    ∃ s : SegmentCase R, s.e=f.e ∧ s.a=f.a ∧ s.scaled=f.scaled ∧
      s.w=w ∧ s.D=D ∧ s.C=C ∧ s.d=d ∧ s.A=a.A ∧ s.B*(a.eta*s.ell)=1 := by
  obtain ⟨i,j,k,l,m,n,u⟩ := h
  have q := a.smallCoeff i j
  have p := a.gap hc
  have e := a.early hc
  have b : 0 ≤ f.r := le_trans f.tie.1 (le_of_lt f.tie.2.1)
  have v := g.vp
  have t := g.dp
  have z := g.gain
  have y := g.val
  have c := g.cap
  have g₁ := g.term
  have f₁ : 0 < Raw.coeff f.b f.c a.k a.m := mul_pos (Raw.loadPos a.lens.part a.m) a.lens.part.kp
  have sz : ν*(1+a.p*f.r) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right k b
    have := mul_le_mul_of_nonneg_left (show 1+a.p*f.r ≤ 400 by grind) (le_of_lt v)
    grind
  have dv : d≤ν^2*D := by
    have := mul_le_mul_of_nonneg_left n (sq_nonneg (a:=ν));grind
  have qv : d≤ν*a.A 2 := by
    have := mul_le_mul_of_nonneg_left a.lens.wm (le_of_lt v)
    have := mul_nonneg (le_of_lt v) (show 0≤1-ν by grind)
    grind
  have sm : d+f.r*(a.p-a.A 1)+Raw.coeff f.b f.c a.k a.m*a.p≤ν^2 := by
    have := mul_le_mul_of_nonneg_left k (le_of_lt f₁)
    have := mul_le_mul_of_nonneg_left m b
    have := mul_le_mul_of_nonneg_right (le_of_lt e) (le_of_lt t)
    grind
  have ix : Raw.coeff f.b f.c a.k a.m ≤ C*f.e^4*d := by
    rw [show C*f.e^4*d=f.e^4*(C*d) by grind,c];grind
  let x : Case R := ⟨f.b,f.c,a.k,f.K,f.L,f.M,f.e,f.scaled,f.a,f.r,D,d,C,ν,w,
    a.P,a.X,a.Y,a.U,a.W,a.A,f.short,f.long,f.left,f.right,a.m,a.n,a.lens.part,
    a.p,a.moment,a.tie,f.ep,f.contrast,f.length,p,v,t,sz,a.slope hc i u,dv,qv,sm,
    g.cp,by grind,ix,g.wp,by have := a.lens.wm;grind⟩
  exact x.segment hc
#print axioms makeCase
end View
end Correct
