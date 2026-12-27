import LatticeStage
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem absSq (x : R) : (norm x)^2=x^2 := by
  unfold norm;rw [magSq,realRe,realIm];grind

theorem costStep (p : Nat → R) (m : Nat) : cost p (m+1)=cost p m+norm (p m) := by
  induction m generalizing p with
  | zero => simp only [cost];grind
  | succ m ih => rw [cost,ih,cost];unfold drop;grind

theorem linearCost (p : Nat → R) (m : Nat) (a b : R) :
    2*a*b*cost p m≤(m:R)*a^2+b^2*energy p m := by
  induction m with
  | zero => rw [cost,Semiring.natCast_zero,show energy p 0=0 from rfl];grind
  | succ m ih =>
    rw [costStep,energyStep,Semiring.natCast_succ]
    have := sq_nonneg (a:=a-b*norm (p m))
    have := congrArg (fun z => b^2*z) (absSq (p m))
    grind

theorem costSq (p : Nat → R) (m : Nat) : (cost p m)^2≤(m:R)*energy p m := by
  cases m with
  | zero => rw [cost,Semiring.natCast_zero];grind
  | succ m =>
    have := linearCost p (m+1) (cost p (m+1)) ((m+1:Nat):R)
    apply (mul_le_mul_iff_of_pos_left (show 0<((m+1:Nat):R) by
      rw [Semiring.natCast_succ];have := cast_nn (R:=R) m;grind)).mp
    grind

def accum (p : Nat → R) (m i : Nat) := partialSum p m-partialSum p i

theorem accumStop (h : stop m p) : stop m (accum p m) := by
  intro i l
  induction i with
  | zero => rw [show m=0 by omega];unfold accum;grind
  | succ i ih =>
    by_cases e : i+1=m
    · rw [e];unfold accum;grind
    have q := ih (by omega)
    unfold accum at *
    rw [show partialSum p (i+1)=partialSum p i+p i from rfl,h i (by omega)];grind

theorem accumPoint (p : Nat → R) (i m : Nat) (l : i≤m) :
    (accum p m i)^2≤(m:R)*energy p m := by
  have h : -(cost p m)≤accum p m i ∧ accum p m i≤cost p m := by
    induction m with
    | zero =>
      rw [show i=0 by omega,cost]
      unfold accum;grind
    | succ m ih =>
      by_cases j : i=m+1
      · rw [j];have := costNN p (m+1);unfold accum;grind
      have := ih (by omega)
      rw [costStep]
      unfold accum at *
      rw [partialSum]
      have := normSides (p m);grind
  have := mul_nonneg (show 0≤cost p m-accum p m i by grind)
    (show 0≤cost p m+accum p m i by grind)
  have := costSq p m
  grind

theorem accumEnergy (p : Nat → R) (m : Nat) :
    energy (accum p m) m ≤ (m:R)^2*energy p m := by
  suffices v : ∀ n,n≤m → energy (accum p m) n≤(n:R)*((m:R)*energy p m) by
    have := v m (le_refl _);grind
  intro n l
  induction n with
  | zero => rw [Semiring.natCast_zero,show energy (accum p m) 0=0 from rfl];grind
  | succ n ih =>
    have := ih (by omega);have := accumPoint p n m (by omega)
    rw [energyStep,Semiring.natCast_succ];grind

#print axioms accumEnergy

end Optical.Lattice
