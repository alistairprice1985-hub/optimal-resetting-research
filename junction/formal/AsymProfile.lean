import AsymScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {x T Y G F N : R}
def m (F x : R) := x^2+3*F
def p (F x : R) := (54*F^2+9*F*x^2+(x^2)^2)/(3*m F x)
def d (N T x : R) := N-T*x^2
def n (N T x : R) := x+d N T x
def profile (F N T Y x : R) : Scaled R :=
  ⟨x,T,Y,m F x,p F x,d N T x,n N T x⟩

def data (K H T Y x : R) : Params R :=
  let L := 4*x
  let u := x+K*(3*x)
  let v := (H-1)*(T*x)
  ⟨K,x,L,u,(u^3-(u-x)^3+K^2*(L-x)^3)/(3*u),T*x,v,1+v,Y⟩

theorem profileEq {K : R} (hx : 0 < x) (hk : 0 < K)
    (k : K*x^2=F) (h : H*x^2*T=N) :
    scaled (data K H T Y x) T=profile F N T Y x := by
  subst F N
  have a : 0 < 3*(x+K*(3*x)) := by
    have := mul_pos hk (show 0 < 3*x by grind)
    grind
  have b : x*((x+K*(3*x))^3-(x+K*(3*x)-x)^3+K^2*(4*x-x)^3)
    =54*(K*x^2)^2+9*(K*x^2)*x^2+(x^2)^2 := by grind
  have e := common hx a ((x+K*(3*x))^3-(x+K*(3*x)-x)^3+K^2*(4*x-x)^3)
  rw [b,show x*(3*(x+K*(3*x)))=3*(x^2+3*(K*x^2)) by grind] at e
  simp only [scaled,data,profile,m,p,n,d]
  congr 1 <;> grind

theorem buildWitness {K : R} (hx : 0 < x) (hk : 1 < K) (hh : 1 < H)
    (k : K*x^2=F) (h : H*x^2*T=N) (t : 0 < T) (a : 0 < Y)
    (s : 4*x<1) (q : (profile F N T Y x).Good w) :
    Witness w H (data K H T Y x) := by
  let z := data K H T Y x
  have h1 := mul_pos (show 0 < K by grind) (show 0 < 3*x by grind)
  have h2 := mul_pos t hx
  have h3 := mul_pos (show 0 < H-1 by grind) h2
  have h4 : 0 < z.n := by change 0 < 1+(H-1)*(T*x); grind
  have e : scaled z T=profile F N T Y x := profileEq hx (by grind) k h
  rw [←e] at q
  obtain ⟨u,v,j⟩ := unscale (z:=z) (t:=T) w hx h4 rfl rfl q
  exact ⟨hk,hx,rfl,s,rfl,show 0 < x+K*(3*x) by grind,rfl,q.sp,q.ps,h2,rfl,rfl,h3,h4,a,q.fits,u,v,j⟩

theorem m0 (F : R) : m F 0=3*F := by unfold m; grind
theorem d0 (N T : R) : d N T 0=N := by unfold d; grind
theorem n0 (N T : R) : n N T 0=N := by unfold n d; grind
theorem p0 (hf : 0 < F) : p F 0=6*F := by
  have h : 0 < 3*m F 0 := by rw [m0]; grind
  unfold p
  have e := cancel (54*F^2+9*F*0^2+((0:R)^2)^2) h
  apply le_antisymm
  all_goals apply (mul_le_mul_iff_of_pos_left h).mp
  all_goals rw [e,m0]; grind
#print axioms buildWitness
end Asym
