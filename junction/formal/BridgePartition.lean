import BridgeMesh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Count
variable {μ ν : Nat → R} {q : Model R} {i j : Nat}

structure Discrete (μ : Nat → R) (A : R) : Prop where
  mono : ∀ i j, i ≤ j → μ i ≤ μ j
  gap : 1 ≤ A^2*μ 0
  escapes : ∀ x, ∃ i, x < μ i

structure Trunc (μ : Nat → R) (t : R) (i : Nat) : Prop where
  low : ∀ j, j<i → μ j ≤ t^2
  high : ∀ j, i ≤ j → t^2 < μ j

theorem Discrete.trunc (h : Discrete μ A) (t : R) : ∃ i, Trunc μ t i := by
  obtain ⟨n,a⟩ := h.escapes (t^2)
  induction n with
  | zero => exact ⟨0,by intro j w; omega,fun j l => lt_of_lt_of_le a (h.mono _ _ l)⟩
  | succ n ih =>
    by_cases b : t^2 < μ n
    · exact ih b
    refine ⟨n+1,?_,fun j l => lt_of_lt_of_le a (h.mono _ _ l)⟩
    intro j l
    exact le_trans (h.mono j n (by omega)) (by grind)

theorem Discrete.threshold (h : Discrete μ A) (v : Trunc μ t i) (l : 0 < i)
    (ht : 0 < t) (p : 1 ≤ A) : 1 ≤ t*A := by
  have e := mul_le_mul_of_nonneg_left (v.low 0 l) (sq_nonneg (a:=A))
  have g := h.gap
  have r := mul_pos ht (show 0 < A by grind)
  by_cases a : t*A<1
  · have := mul_pos (show 0 < 1-t*A by grind) (show 0 < 1+t*A by grind)
    grind
  grind

theorem Trunc.joinLow (a : Trunc μ t i) (b : Trunc ν t j) :
    ∀ k, k<i+j → join i μ ν k ≤ t^2 := by
  intro k l
  unfold join
  split
  · exact a.low _ (by omega)
  exact b.low _ (by omega)

structure Blocks (q : Model R) (A D : R) : Prop where
  left : Discrete q.x.μ A
  right : Discrete q.y.μ A
  split : ∃ j : Nat, (j:R) ≤ A*D ∧ ∀ p : Nat, 0<p →
    ∀ t n k, Trunc q.x.μ t n → Trunc q.y.μ t k →
      ∃ m : Mesh R, (∀ i, i<j*p → BlockCell (m.len i) (m.mass i) A p) ∧
        Orthogonal m (join n q.x.μ q.y.μ) (n+k) (j*p)

theorem Blocks.partition (h : Blocks q A D) (hc : CompleteUnit R)
    (ha : 1 ≤ A) (ht : 0 < t) :
    ∃ i j, Cut q t i j ∧ Partition (i+j) (10*t) A D := by
  obtain ⟨i,a⟩ := h.left.trunc (10*t)
  obtain ⟨j,b⟩ := h.right.trunc (10*t)
  have u : 0 < 10*t := by grind
  have e : (10*t)^2=100*t^2 := by grind
  refine ⟨i,j,⟨fun k l => e ▸ a.high k l,fun k l => e ▸ b.high k l⟩,?_⟩
  by_cases z : i+j=0
  · exact Or.inl z
  have l : 1 ≤ 10*t*A := by
    by_cases p : 0 < i
    · exact h.left.threshold a p u ha
    exact h.right.threshold b (by omega) u ha
  obtain ⟨N,size,split⟩ := h.split
  obtain ⟨p,m,v⟩ := stepCount hc (zero_lt_one (R:=R)) (show 0 < 10*t*A by grind)
  have hp : 0 < p := by
    by_cases q : p=0
    · rw [q,Semiring.natCast_zero] at m; grind
    omega
  obtain ⟨M,y,g⟩ := split p hp _ _ _ a b
  refine Or.inr ⟨l,N,p,M,size,by grind,by grind,?_,fun i k => (y i k).cell ha⟩
  exact g.spectral (a.joinLow b) y

#print axioms Blocks.partition

end Bridge
