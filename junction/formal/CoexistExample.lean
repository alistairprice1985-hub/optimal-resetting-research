import CoexistCert
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist.Sample
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Q

theorem u1 : val R one = 1 := by rw [one,number,Semiring.natCast_one]
theorem u2 : val R (lit 2) = 2 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u3 : val R (lit 3) = 3 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u4 : val R (lit 4) = 4 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u6 : val R (lit 6) = 6 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u9 : val R (lit 9) = 9 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u12 : val R (lit 12) = 12 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u24 : val R (lit 24) = 24 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u120 : val R (lit 120) = 120 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u720 : val R (lit 720) = 720 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm
theorem u1000000000000 : val R (lit 1000000000000) = 1000000000000 := by rw [number]; exact (Semiring.ofNat_eq_natCast _).symm

theorem Dval : val R D = (val R C-1)*val R T := by
  rw [D,Q.mul,C,number,number]
  have e := Semiring.natCast_add (α:=R) (10^224-1) 1
  rw [show 10^224-1+1=(10^224:Nat) by decide +kernel,Semiring.natCast_one] at e
  rw [e]
  grind

theorem cube (m k a L : R) (u : m = a+k*(3*a)) (v : L = 4*a) :
    3*(k*(3*a))*(k*(3*a))*a+3*(k*(3*a))*a*a+a*a*a+
    k*k*(3*a)*(3*a)*(3*a) = m^3-(m-a)^3+k^2*(L-a)^3 := by
  rw [u,v]
  grind

theorem Lval : val R L = 4*val R A := by rw [L,Q.mul,u4]
theorem Mval : val R M = val R A + val R C*(3*val R A) := by
  rw [M,Q.add,Q.mul,Q.mul,u3]
theorem pval : val R p = (val R M ^3-(val R M-val R A)^3+val R C^2*(val R L-val R A)^3)/(3*val R M) := by
  simp only [p,H,Q.div,Q.add,Q.mul,u3]
  rw [cube _ _ _ _ Mval Lval]

def data (R : Type) [Field R] : Params R :=
  ⟨val R C,val R A,val R L,val R M,val R p,val R T,val R D,val R N,val R Y⟩

theorem exampleCert : Cert (data R) := by
  have e := arithmetic R
  simp only [A1,A2,Qstar,V,Q.add,Q.mul,Q.div,u1,u2,u6,u9,u12,u24,u120,u720,u1000000000000] at e
  obtain ⟨k,l,sp,ps,fits,near,close,first,last,bend⟩ := e
  constructor
  · exact k
  · exact Q.pos _
  · exact Lval
  · exact l
  · exact Mval
  · exact Q.pos _
  · exact pval
  · exact sp
  · exact ps
  · exact Q.pos _
  · exact Dval
  · change val R N = 1+val R D
    rw [N,Q.add,u1]
  · exact Q.pos _
  · exact Q.pos _
  · exact Q.div M N
  · exact Q.pos _
  · exact fits
  · exact near
  · exact close
  · exact first
  · exact last
  · simpa only [data,ub,uq,ua,uv,Semiring.pow_two] using bend
#print axioms exampleCert
end Coexist.Sample
