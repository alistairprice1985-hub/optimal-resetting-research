import Lattice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {b : Nat}

structure Strip (p : Nat → R) (m b : Nat) : Prop where
  width : b≤m
  supp : stop m p
  early : ∀ i,i+b<m → p i=0
  flat : ∀ i,i+b<m → diff p i=0
  size : ∀ i,i<m → norm (p i)≤1
  slope : ∀ i,i<m → (b:R)*norm (diff p i)≤5

theorem suffixSum (l : b≤m) (q : ∀ i,i+b<m → p i=0) (e : ∀ i,i<m → p i≤x) :
    partialSum p m≤(b:R)*x := by
  induction b generalizing m with
  | zero =>
    suffices h : partialSum p m=0 by rw [h,Semiring.natCast_zero];grind
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [partialSum,q m (by omega),ih (by omega) (fun i h => q i (by omega)) (fun i h => e i (by omega))]
      grind
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      have := ih (m:=m) (by omega) (fun i h => q i (by omega)) (fun i h => e i (by omega))
      have := e m (by omega)
      rw [partialSum,Semiring.natCast_succ];grind

theorem Strip.bounds (h : Strip p m b) :
    cost p m≤(b:R) ∧ energy p m≤(b:R) ∧ (b:R)*energy (diff p) m≤25 := by
  have z : cost p m=partialSum (fun i => norm (p i)) m := by
    clear h
    induction m with
    | zero => rfl
    | succ n ih => rw [costStep,partialSum,ih]
  rw [z]
  refine ⟨?_,?_,?_⟩
  · have := suffixSum h.width (p:=fun i => norm (p i))
      (fun i j => by dsimp only;rw [h.early i j,normPos (le_refl _)]) h.size
    rw [Semiring.mul_one] at this;exact this
  · have := suffixSum h.width (p:=fun i => (p i)^2) (x:=1)
      (fun i j => by dsimp only;rw [h.early i j];grind) (fun i j => by
        dsimp only;rw [←absSq];have := powWeak (normNN _) (h.size i j) 2;grind)
    rw [Semiring.mul_one] at this;exact this
  by_cases e : b=0
  · rw [e,Semiring.natCast_zero];grind
  have j : 0<(b:R) := by
    obtain ⟨v,rfl⟩ : ∃ v,b=v+1 := ⟨b-1,by omega⟩
    exact cast_pos _
  have r := suffixSum h.width (p:=fun i => (b:R)^2*(diff p i)^2) (x:=25)
      (fun i l => by dsimp only;rw [h.flat i l];grind)
      (fun i l => by
        have := powWeak (mul_nonneg (le_of_lt j) (normNN _)) (h.slope i l) 2
        rw [Moments.pow_mul_base,absSq] at this;grind)
  rw [Count.sum_scale] at r
  apply (mul_le_mul_iff_of_pos_left j).mp
  unfold energy;grind

#print axioms Strip.bounds

end Optical.Lattice
