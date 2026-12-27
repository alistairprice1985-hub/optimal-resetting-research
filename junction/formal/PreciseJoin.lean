import PreciseWindows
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
variable [Euclidean R] {G:Plane R} {f:R→R}

theorem join (hc:CompleteUnit R) (hk:0<K) (hz:0<Z) (o:Focus F n K Z r G)
    (endp:K*r≤Z^2) (a:Listed f M x (n+1) l)
    (base:Roots (Stationary F) n r (fun i=>l (i+1)))
    (w:Wide l (n+1) (p+4)) (few:Few (fun i=>l (i+1)) n K t B)
    (ht:0<t) (h:Z≤2^j*t*((p:R)+1)) :
    ((n+1:Nat):R) ≤ B+2+8*(j:R)*((p:R)+4)+600*((p:R)+1) := by
  obtain ⟨m,i,u,v⟩:=Count.splitAt base hk t
  have low:=few m i (fun j a=>le_of_lt (u j a))
  let b:=m+1+4*(2*j)*(p+4)
  have pa:=mul_pos (Moments.power_pos (show (0:R)<2 by grind) j) ht
  have y:=high hc hk hz pa o endp (Count.tailRoots base b) (by omega)
    (fun k z=>advance (k:=b+k) hk w a v (by unfold b;omega) (by omega))
  have z:((n-b:Nat):R)≤600*((p:R)+1):=
    (mul_le_mul_iff_of_pos_right pa).mp (by grind)
  have l:=upperLabel (n:=n) (j:=j) (p:=p+4) low z
  rw [show ((p+4:Nat):R)=(p:R)+4 by rw [Semiring.natCast_add];grind] at l
  grind

#print axioms join

end Prism.Precision
