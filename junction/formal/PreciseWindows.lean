import PreciseHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

open BarrierCap
variable {f:R→R}

theorem advance (hk:0<K) (w:Wide l (n+1) p) (o:Listed f M x (n+1) l)
    (lo:∀i,m≤i → i<n → t^2≤K*l (i+1)) (a:m+1+4*(2*j)*p≤k) (b:k<n) :
    (2^j*t)^2≤K*l (k+1):=by
  have h:Wide (fun i=>l (m+i)) (n+1-m) p:=by
    intro i u q
    dsimp only
    rw [←Nat.add_assoc]
    exact w _ (by omega) (by omega)
  have u:=h.block (j:=2*j) (o.positive (i:=m+1) (by omega)) (by omega)
  have v:=lo (m+1) (by omega) (by omega)
  have r:l (m+(2+4*(2*j)*p))≤l (k+1):=by
    by_cases c:m+(2+4*(2*j)*p)=k+1
    · rw [c];exact le_refl _
    exact le_of_lt (o.ordered (by omega) (by omega))
  have e:=mul_le_mul_of_nonneg_left v (High.pow_nn (show (0:R)≤2 by grind) (2*j))
  have g:=mul_le_mul_of_nonneg_left (le_trans u r) (le_of_lt hk)
  rw [Moments.pow_mul_base,Moments.pow_mul_exp,Nat.mul_comm j 2]
  grind

theorem upperLabel (a:(m:R)≤B)
    (b:((n-(m+1+4*(2*j)*p):Nat):R)≤A) :
    ((n+1:Nat):R)≤B+2+8*(j:R)*(p:R)+A:=by
  have z:=natCast_le_natCast_of_le (R:=R) _
    (m+1+4*(2*j)*p+(n-(m+1+4*(2*j)*p))+1) (show n+1≤_ by omega)
  simp only [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_one] at z
  grind (ematch := 0)
#print axioms advance
#print axioms upperLabel

end Prism.Precision
