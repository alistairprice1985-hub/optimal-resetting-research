import OpticJoin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
namespace Optical.Join
open Optical.Taper Optical.Lattice
open Short.RI Short.Vol
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y z w r h l L B X K D ε γ : R}
variable {n k j i m N : Nat} {p q : Nat → R} {E : R → R} {u v U V : C R}
theorem grid (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (hn : 0<n)
    (zp : 0<z) (dp : 0<d) (d1 : d≤1) (sp : 0<s) (l : 1≤L) (ep : 0<ε)
    (tiny : 10^30*z*(n:R)^2≤1) : Nonempty (Grid E n z d s L ε) := by
  have nn := natCast_le_natCast_of_le (R:=R) 1 n hn
  rw [Semiring.natCast_one] at nn
  have v : 0<(n:R) := by grind
  have p : 0<2*(384*z*(n:R)^2) := by have := mul_pos zp (mul_pos v v);grind
  obtain ⟨k,kp,m⟩ := onGrid hc e (2*n+1) hn p dp zero_lt_one (le_refl _) l ep sp
  obtain ⟨h,a,J,f,g⟩ := m k (le_refl _)
  have t := mul_pos zp (mul_pos v v)
  exact ⟨⟨k,J,h,a,hn,zp,d1,sp,ep,kp,f,g J (le_refl _),by grind⟩⟩

theorem expPower (e : Switch.BM.Exponential E) (x : R) (k : Nat) :
    E x ^ k = E ((k:R)*x) := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,e.zero]
  | succ k ih =>
    rw [Semiring.pow_succ,ih,←e.add,Semiring.natCast_succ]
    congr 1
    grind

theorem Grid.step (G : Grid E n z d s L ε) : 0<G.h*d :=
  mul_pos G.setup.clock.pos G.setup.dp

theorem Grid.inv (G : Grid E n z d s L ε) :
    E (2*(G.h*d))*E (-2*(G.h*d))=1 := by
  rw [←G.setup.exp.add,show 2*(G.h*d)+ -2*(G.h*d)=0 by grind,G.setup.exp.zero]

theorem Grid.power (G : Grid E n z d s L ε) (x : R) :
    E (x*(G.h*d))^G.k=E (x*s) := by
  rw [expPower G.setup.exp]
  congr 1
  have q:=congrArg (fun y=>x*y) G.span
  grind
