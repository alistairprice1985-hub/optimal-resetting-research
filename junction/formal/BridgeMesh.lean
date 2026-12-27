import BridgeSpectrum
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Moments Count
variable {μ ν : Nat → R} {m : Mesh R}

/-- Block certificate from either the initial interval or a dyadic
    interval of width W beginning at distance X, tested against min(t,X). -/
structure BlockCell (x y A : R) (p : Nat) : Prop where
  len : 0 < x
  mass : 0 ≤ y
  data : ∃ W M, 0 < W ∧ 0 < M ∧ (p:R)*(x*M+y*W)=2*(W*M) ∧
    ((W ≤ 1 ∧ M ≤ W) ∨ (∃ X B, W ≤ X ∧ X^2*M ≤ B ∧ B ≤ A^2*X))

theorem BlockCell.cell (h : BlockCell x y A p) (a : 1 ≤ A) : Cell x y A p := by
  obtain ⟨W,M,u,v,e,b⟩ := h.data
  refine ⟨le_of_lt h.len,h.mass,W,M,u,v,?_,e⟩
  rcases b with l|⟨X,B,r,q,k⟩
  · have := Count.product (le_of_lt u) (le_of_lt v) (show W ≤ A by grind) (show M ≤ A by grind)
    grind
  have p := mul_le_mul_of_nonneg_right r (le_of_lt v)
  have z : X*M ≤ A^2 := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < X by grind)).mp
    grind
  exact le_trans p z

/-- Test the gradient of the mode combination against a constant
    on the interval from the cell's left endpoint to a maximum.
    Completing the square gives the cell restriction. -/
theorem restriction {E m L v y : R}
    (p : 0 < L) (q : 0 ≤ m) (cap : y ≤ m*v^2)
    (test : ∀ a b, 0 ≤ a^2*E-2*a*b*v+b^2*L) :
    0 ≤ E ∧ y ≤ L*m*E := by
  have h := test 1 0
  have s := test L v
  have u : v^2 ≤ L*E := by
    apply (mul_le_mul_iff_of_pos_left p).mp
    grind
  have := mul_le_mul_of_nonneg_left u q
  constructor <;> grind

structure Orthogonal (m : Mesh R) (μ : Nat → R) (n k : Nat) : Prop where
  eval : ∀ i, i<k → Linear (m.eval i)
  gram : ∀ x, Support x n → partialSum (m.weightedMass x) k=normVec x n ∧
    partialSum (m.kinetic x) k=partialSum (fun i => μ i*(x i)^2) n
  max : ∀ x, Support x n → ∀ i, i<k → ∃ y,
    m.weightedMass x i ≤ m.mass i*y^2 ∧
    ∀ a b, 0 ≤ a^2*m.kinetic x i-2*a*b*(y-m.eval i x)+b^2*m.len i

theorem energyLE (h : ∀ i, i<n → μ i ≤ r) (x : Vec R) :
    partialSum (fun i => μ i*(x i)^2) n ≤ r*normVec x n := by
  induction n with
  | zero => unfold normVec; simp only [partialSum]; grind
  | succ n ih =>
    have p := ih (fun i s => h i (by omega))
    have e := mul_le_mul_of_nonneg_right (h n (by omega)) (sq_nonneg (a:=x n))
    rw [partialSum,show normVec x (n+1)=normVec x n+(x n)^2 from rfl]
    grind

theorem Orthogonal.spectral (h : Orthogonal m μ n k)
    (b : ∀ i, i<n → μ i ≤ t^2) (v : ∀ i, i<k → BlockCell (m.len i) (m.mass i) A p) :
    SpectralData m n k t := by
  refine ⟨h.eval,?_,?_,?_⟩
  · intro x s l
    rw [(h.gram x s).1]
    exact normPos x s l
  · intro x s
    rw [(h.gram x s).1,(h.gram x s).2]
    exact energyLE b x
  intro x s i a z
  obtain ⟨y,q,l⟩ := h.max x s i a
  apply restriction (v i a).len (v i a).mass q
  intro c d
  have w := l c d
  rw [z] at w
  grind

#print axioms Orthogonal.spectral

end Bridge
