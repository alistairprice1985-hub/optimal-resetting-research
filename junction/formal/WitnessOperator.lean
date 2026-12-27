import WitnessScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

open Moments
variable {S V U P J G : Table R}

def operator (S V : Table R) (x : R) :=
  2*S 0 x*V 2 x+2*S 1 x*V 1 x

def flow (S V : Table R) := convolution S (convolution S (Count.velocity V))

theorem flowZero (S V : Table R) (x : R) :
    flow S V 0 x = (S 0 x)^2*V 1 x := by
  rw [flow,convZero,convZero]
  unfold Count.velocity
  rw [Semiring.natCast_one]
  grind

theorem flowOne (S V : Table R) (x : R) :
    Count.velocity (flow S V) 0 x = S 0 x * operator S V x := by
  simp only [flow,Count.velocity,convolution,partialSum,Nat.sub_zero,
    Nat.sub_self,Semiring.natCast_succ,Semiring.natCast_zero,operator]
  grind

theorem flowLadder (d : Ladder S (N+1)) (v : Ladder V (N+2)) :
    Ladder (flow S V) (N+1) := multiply d (multiply d (motion v))

theorem truncated {a : Table R} (d : Ladder a N) (h : n≤N) : Ladder a n :=
  fun i hi => d i (by omega)

theorem diffLadder (j : Ladder J N) (g : Ladder G N) :
    Ladder (fun i x => J i x-G i x) N := by
  intro i hi
  apply ((j i hi).sub (g i hi)).eq
  intro y
  grind

theorem fluxEq (d : Ladder S (N+1)) (v : Ladder V (N+2))
    (j : Ladder J N) (g : Ladder G N) (hs : 0<s)
    (e : ∀ x, 0<x → J 0 x-G 0 x=operator S V x) (i : Nat) (hi : i≤N) :
    scaled s (4*s*(4*s*1)) (Count.velocity (flow S V)) i =
    conv (scaled s 1 S) (scaled s (4*s*(4*s*1)) (fun i x => J i x-G i x)) i := by
  have f : ∀ x, 0<x → S 0 x*(J 0 x-G 0 x)=Count.velocity (flow S V) 0 x := by
    intro x p
    rw [e x p,flowOne]
  rw [convPrim (truncated d (by omega)) (diffLadder j g) (motion (flowLadder d v))
    hs f _ _ i hi,Semiring.one_mul]

theorem scaledFlow (S V : Table R) (s : R) :
    scaled s (4*s*1) (flow S V)=conv (scaled s 1 S)
      (conv (scaled s 1 S) (scaled s (4*s*1) (Count.velocity V))) := by
  rw [scaledProduct,scaledProduct,Semiring.one_mul,Semiring.one_mul]
  rfl

theorem scaledMul (d : Ladder U N) (p : Ladder P N) (v : Ladder V N) (hs : 0<s)
    (e : ∀ x, 0<x → V 0 x=U 0 x*(α*P 0 x)) (i : Nat) (hi : i≤N) :
    conv (scaled s 1 U) (scaled s α P) i=scaled s 1 V i := by
  let F := fun j x => α*P j x
  have l : Ladder F N := by
    intro j hj
    apply ((Der.const α).mul (p j hj)).eq
    intro x
    unfold F
    grind
  have a : scaled s α P=scaled s 1 F := by
    funext j
    unfold scaled F
    grind
  rw [a,convPrim d l v hs (fun x h => (e x h).symm) _ _ i hi,Semiring.one_mul]

#print axioms fluxEq

end Witness
