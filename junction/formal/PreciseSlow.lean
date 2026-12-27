import PreciseWeighted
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

variable [Euclidean R] {G:Plane R}

theorem prefixRoots {n m:Nat} (r:Roots F n x τ) (w:m≤n) : Roots F m x τ :=
  ⟨fun i hi=>r.range i (by omega),fun i j a q=>r.mono i j a (by omega),
   fun i j a q=>r.vanish i j a (by omega)⟩

theorem slow (hc:CompleteUnit R) (hk:1≤K) (dd:1≤D) (endp:K*r≤Z^2)
    (hp:0<t) (ht:t*D≤X) (hz:0<Z) (kk:K≤2^p)
    (l:Bridge.Long F n K Z 200000 D) (o:Focus F n K Z r G)
    (base:Roots (Stationary F) n r τ) :
    Few τ n K t (2*(p:R)+24+10^24*X) := by
  obtain ⟨a,h,c,L,g,pa,_,w,z,u,band⟩:=splitData l hc hk (by grind)
    (o.ladder _) o.path o.tan r
  intro m mn bound
  have k:0<K:=by grind
  obtain ⟨i,hi,bef,aft⟩:=Count.splitAt (prefixRoots base mn) k a
  have small:=smallRank hc hk kk z (o.ladder _) u (show i≤n by omega)
    (prefixRoots base (by omega)) bef
  have cost:=paidBand hc k pa w hz dd (by grind) hp endp (o.ladder _) band
    (show m-i≤n by omega) (Count.tailRoots (prefixRoots base mn) i)
    (fun j hj=>aft (i+j) (by omega) (by omega)) (fun j hj=>bound (i+j) (by omega))
  have nn:=mul_pos hp (show 0<D by grind)
  have y:=natCast_le_natCast_of_le (R:=R) _ _ small
  rw [Semiring.natCast_add,Semiring.natCast_mul] at y
  rw [show (m:R)=(i:R)+((m-i:Nat):R) by rw [←Semiring.natCast_add,show i+(m-i)=m by omega]]
  grind (ematch := 0)
#print axioms slow

end Prism.Precision
