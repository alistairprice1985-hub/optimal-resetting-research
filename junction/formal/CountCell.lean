import CountRank
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

/-- Cell length x and mass y inside a block with length W and mass M.
    Equal cell mass for dx/W + v dx/M is written without denominators. -/
structure Cell (x y A : R) (p : Nat) : Prop where
  width : 0 ≤ x
  mass : 0 ≤ y
  block : ∃ W M : R, 0 < W ∧ 0 < M ∧ W*M ≤ A^2 ∧
    (p:R)*(x*M + y*W) = 2*(W*M)

theorem Cell.strict {l m u : R} (h : Cell l m A p) (hu : 0 < u) (a1 : 1 ≤ A)
    (hp : u*A < (p:R)) : u^2*(l*m) < 1 := by
  obtain ⟨W,M,w,m1,v,e⟩ := h.block
  have wm := mul_pos w m1
  have sq := sq_nonneg (a:=(p:R)*(l*M-m*W))
  have eq : ((p:R)*(l*M+m*W))^2 = (2*(W*M))^2 := by rw [e]
  have ineq : (p:R)^2*(l*m) ≤ W*M := by
    apply (mul_le_mul_iff_of_pos_left wm).mp
    have el : ((p:R)*(l*M+m*W))^2 ≤ (2*(W*M))^2 := by rw [eq]; exact le_refl _
    clear e eq
    grind
  have p0 := mul_pos hu (show 0 < A by grind)
  have sq1 := mul_pos (show 0 < (p:R)-u*A by grind) (show 0 < (p:R)+u*A by grind)
  have sq2 := mul_pos (show (0:R) < p by grind) (show (0:R) < p by grind)
  have hq := mul_le_mul_of_nonneg_left ineq (sq_nonneg (a:=u))
  have hq2 := mul_le_mul_of_nonneg_left v (sq_nonneg (a:=u))
  apply (mul_lt_mul_iff_of_pos_left sq2).mp
  grind

/-- Energy and mass of a spectral vector partition into finite sums.
    If the evaluation at the cell's left endpoint is zero, assume the
    elementary interval estimate ∫v|f|² ≤ |I|∫v · ∫|f'|². -/
structure Mesh (R : Type) where
  len : Nat → R
  mass : Nat → R
  eval : Nat → Vec R → R
  kinetic : Vec R → Nat → R
  weightedMass : Vec R → Nat → R

structure SpectralData (m : Mesh R) (n k : Nat) (u : R) : Prop where
  linear : ∀ i, i < k → Linear (m.eval i)
  positive : ∀ v, Support v n → (∃ i, v i ≠ 0) → 0 < partialSum (m.weightedMass v) k
  rayleigh : ∀ v, Support v n →
    partialSum (m.kinetic v) k ≤ u^2*partialSum (m.weightedMass v) k
  restriction : ∀ v, Support v n → ∀ i, i < k → m.eval i v = 0 →
    0 ≤ m.kinetic v i ∧ m.weightedMass v i ≤ m.len i*m.mass i*m.kinetic v i

theorem strict_sum (h : ∀ i, i < k → 0 ≤ y i ∧
    (y i = 0 → x i ≤ 0) ∧ (0 < y i → x i < y i)) :
    (partialSum y k = 0 ∧ partialSum x k ≤ 0) ∨ partialSum x k < partialSum y k := by
  induction k with
  | zero => simp only [partialSum]; grind
  | succ j ih =>
    have w := ih (fun i hi => h i (by omega))
    obtain ⟨l,p,q⟩ := h j (by omega)
    rw [partialSum,partialSum]
    by_cases e : y j = 0
    · have := p e; grind
    have := q (by grind)
    grind

theorem spectralRank {m : Mesh R} {u : R} (hu : 0 < u) (a1 : 1 ≤ A)
    (hp : u*A < (p:R)) (h : SpectralData m n k u)
    (cells : ∀ i, i < k → Cell (m.len i) (m.mass i) A p) : n ≤ k := by
  by_cases e : n ≤ k
  · exact e
  obtain ⟨v,l,t,z⟩ := kernel _ h.linear (show k < n by omega)
  have a := h.positive v l t
  have b := h.rayleigh v l
  have q := mul_pos (power_pos hu 2) a
  have w : ∀ i, i < k → 0 ≤ m.kinetic v i ∧
      (m.kinetic v i = 0 → u^2*m.weightedMass v i ≤ 0) ∧
      (0 < m.kinetic v i → u^2*m.weightedMass v i < m.kinetic v i) := by
    intro i hi
    obtain ⟨nn,le⟩ := h.restriction v l i hi (z i hi)
    have s := mul_le_mul_of_nonneg_left le (sq_nonneg (a:=u))
    refine ⟨nn,?_,?_⟩
    · intro he; rw [he] at s; grind
    · intro hg
      have := mul_lt_mul_of_pos_right ((cells i hi).strict hu a1 hp) hg
      grind
  have r := strict_sum (k:=k) (x:=fun i => u^2*m.weightedMass v i) (y:=m.kinetic v) w
  rw [sum_scale] at r
  grind

/-- At the chosen frequency u below the gap the subspace is empty.
    Otherwise the two arms have at most A D blocks in total and one
    common cell count p per block, with p = floor(u A)+1. -/
def Partition (n : Nat) (u A D : R) :=
  n = 0 ∨ (1 ≤ u*A ∧ ∃ (j p : Nat) (m : Mesh R), (j:R) ≤ A*D ∧
    u*A < (p:R) ∧ (p:R) ≤ 1+u*A ∧ SpectralData m n (j*p) u ∧
    ∀ i, i < j*p → Cell (m.len i) (m.mass i) A p)

theorem spectralCount {u : R} (hu : 0 < u) (a1 : 1 ≤ A) (hd : 1 ≤ D)
    (h : Partition n u A D) : (n:R) ≤ 2*A^2*D*u := by
  rcases h with zero|⟨lo,j,p,m,hj,hp,up,s,mesh⟩
  · rw [zero,Semiring.natCast_zero]
    have := mul_nonneg (sq_nonneg (a:=A)) (mul_nonneg
      (show 0 ≤ D by grind) (show 0 ≤ u by grind))
    grind
  have e := spectralRank hu a1 hp s mesh
  have f := natCast_le_natCast_of_le (R:=R) _ _ e
  rw [Semiring.natCast_mul] at f
  have := product (cast_nn j) (cast_nn p) hj (show (p:R) ≤ 2*u*A by grind)
  grind

#print axioms spectralCount

end Count
