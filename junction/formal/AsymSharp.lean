import AsymSpatial
import AsymThreshold
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {b c s G A Y L x : R}
open Short.Vol

def Tie (b c H L : R) : Prop :=
  ∃ z : Params R, z.L=L ∧ 0<z.a ∧ z.L=4*z.a ∧ z.L<1 ∧
    1<z.K ∧ z.K≤H ∧ (9*H*L^2<4 → z.K=H) ∧
    ∃ y, 0<y ∧ 0<z.t ∧ y+z.t<1 ∧ ∃ M : R → R,
      (∀ r, 0 ≤ r → ∀ u, Spatial b c z H y r u ↔ u=M r) ∧
      (∃ d, 0<d ∧ RightSlope M d) ∧
      (∀ r, 0 ≤ r → M 0 ≤ M r) ∧ ∃ r, 0<r ∧ M r=M 0

theorem tie {C S : R → R → R} (hc : CompleteUnit R) (e : Witness w H z)
    (t : Transfer 1 (fun _ => 1) C S) {a : Road w Y} (k : Match C S a)
    (y0 : z.Y=Y) (u : z.L=L) (v : z.K≤H) (eq : 9*H*L^2<4 → z.K=H) :
    Tie w.b w.c H L := by
  subst Y
  obtain ⟨M,⟨y,l,r,p,h,j⟩,f⟩ := spatial hc e t k
  have := e.fits
  exact ⟨z,u,e.a,e.L,e.length,e.K,v,eq,y,l,e.t,by grind,M y,
    f y ⟨le_of_lt l,le_of_lt r⟩,p,h,j⟩

theorem constants (hb : 0 < b) (h : 0 < c) (unit : b+c=1)
    (gap : 4*(b^2+c^2)<9*s^2) :
    ∃ A G, 6*A=b^2+c^2 ∧ 16*G=s^2 ∧ 0<A ∧ A<1/6 ∧ A<6*G := by
  have hs := cancel (b^2+c^2) (show (0:R)<6 by grind)
  have ht := cancel (s^2) (show (0:R)<16 by grind)
  have cap := cancel (1:R) (show (0:R)<6 by grind)
  have := mul_pos hb h
  have := mul_pos hb hb
  have := mul_pos h h
  have sum : b^2+c^2+2*(b*c)=1 := by
    rw [show b^2+c^2+2*(b*c)=(b+c)^2 by grind,unit,Semiring.one_pow]
  refine ⟨_,_,hs,ht,?_,?_,?_⟩
  · apply (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp
    rw [hs]; grind
  · apply (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp
    rw [hs,cap]; grind
  grind

theorem lengthEq (hx : 0 < x) (hl : 0 < L) (h : 1 < H)
    (k : H*x^2=G) (l : H*L^2=s^2) (g : 16*G=s^2) :
    4*x=L := by
  have i : (4*x)^2=L^2 := by
    have j : 0 < H := by grind
    apply le_antisymm
    all_goals apply (mul_le_mul_iff_of_pos_left j).mp
    all_goals grind
  have j : 0 < 4*x+L := by grind
  have eq : (4*x+L)*(4*x)=(4*x+L)*L := by
    rw [show (4*x+L)*(4*x)=(4*x)^2+L*(4*x) by grind,i]
    grind
  apply le_antisymm
  all_goals apply (mul_le_mul_iff_of_pos_left j).mp
  all_goals rw [eq]; exact le_refl _

/-- All fixed junction positions, all fixed supercritical scaled lengths,
and every sufficiently large contrast. The short arm is behind the reset. -/
theorem sharp (hc : CompleteUnit R) (hb : 0 < b) (h : 0 < c) (unit : b+c=1)
    (gap : 4*(b^2+c^2)<9*s^2) :
    ∃ H₀ : R, ∀ H, H₀ < H → 1 < H ∧ (∃ L, 0 < L ∧ H*L^2=s^2) ∧
      ∀ L, 0 < L → H*L^2=s^2 → Tie b c H L := by
  obtain ⟨A,G,u,g,p,q,v⟩ := constants hb h unit gap
  obtain ⟨F,N,Y,i,j,k⟩ := choose hb h p q v
  obtain ⟨C,S,t,kt⟩ := pairExists hc zero_lt_one (Band.speed R)
  obtain ⟨w,wb,wc,a,e⟩ := road hc kt hb h unit Y
  have wa : w.A=A := by
    have d := w.angle
    rw [wb,wc] at d
    grind
  rw [←wb,←wc,←wa] at i
  obtain ⟨H₀,m⟩ := finiteThreshold hc i j k
  refine ⟨H₀,?_⟩
  intro H hh
  obtain ⟨l,⟨x,hx,r⟩,f⟩ := m H hh
  refine ⟨l,⟨4*x,by grind,by grind⟩,?_⟩
  intro L hl sL
  obtain ⟨z,d,zY,za,zh,ze⟩ := f x hx r
  have uL : z.L=L := by rw [d.L,za,lengthEq hx hl l r sL g]
  rw [←wb,←wc]
  apply tie hc d t e zY uL zh
  intro near
  apply ze
  have cap := cancel (1:R) (show (0:R)<6 by grind)
  apply (mul_lt_mul_iff_of_pos_left (show (0:R)<6 by grind)).mp
  rw [cap]
  grind

#print axioms sharp
end Asym
