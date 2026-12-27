import OpticSeed
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def truncate (p : Nat → R) (n : Nat) : Nat → R := fun i => if i<n then p i else 0
theorem truncStop (p : Nat → R) (n : Nat) : stop n (truncate p n) := by
  intro i a;rw [truncate,if_neg (by omega)]

theorem prefixEq (h : ∀ i,i<n → p i=q i) (z : C R) :
    valP p n z=valP q n z ∧ cost p n=cost q n := by
  induction n generalizing p q with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (p:=drop p) (q:=drop q) (fun i l => h (i+1) (by omega))
    rw [valP,valP,cost,cost,h 0 (by omega),a,b]
    exact ⟨rfl,rfl⟩

theorem costSum (p : Nat → R) (n : Nat) : cost p n=Moments.partialSum (fun i => norm (p i)) n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [cost,Count.sum_head,ih];rfl

def grid (p : Nat → R) (n : Nat) := initial (truncate (drop p) n) (1+p 0)
theorem gridGood (h : 1024*cost p (n+1)≤1) :
    (grid p n).Good n ∧ 99≤100*(1+p 0) ∧ 100*(1+p 0)≤101 := by
  have i := normSides (p 0)
  have j := normNN (p 0)
  have k := costNN (drop p) n
  rw [cost] at h
  refine ⟨seed (truncStop _ _) (by grind) ?_,by grind,by grind⟩
  have e := (prefixEq (p:=truncate (drop p) n) (q:=drop p) (n:=n)
    (fun i l => by rw [truncate,if_pos l]) (real 0)).2
  rw [e];grind
theorem gridValue (h : 1024*cost p (n+1)≤1) (l : mag z≤1) :
    real (1+p 0)*gain ((grid p n).reflect n z)=real 1+valP p (n+1) z := by
  have e := (prefixEq (p:=truncate (drop p) n) (q:=drop p) (n:=n)
    (fun i l => by rw [truncate,if_pos l]) z).1
  rw [grid,startEq (truncStop _ _) (gridGood h).1 l,packet,e,valP]
  apply Bridge.ext <;> simp <;> grind
#print axioms gridValue
end Optical
