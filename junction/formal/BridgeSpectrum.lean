import BridgeWronskian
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
variable {v : Nat → R} {φ : R → R} {u : Table R}

def normVec (x : Vec R) (n : Nat) := partialSum (fun i => (x i)^2) n

theorem normNN' (x : Vec R) (n : Nat) : 0 ≤ normVec x n := by
  unfold normVec
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [partialSum]
    have := sq_nonneg (a:=x n)
    grind

theorem normPos (x : Vec R) (l : Support x n) (s : ∃ i, x i≠0) :
    0 < normVec x n := by
  obtain ⟨i,e⟩ := s
  have p : i < n := by
    by_cases a : n ≤ i
    · exact False.elim (e (l i a))
    omega
  clear l
  induction n with
  | zero => omega
  | succ n ih =>
    have a : normVec x (n+1) = normVec x n+(x n)^2 := rfl
    rw [a]
    by_cases h : i=n
    · subst i
      have := normNN' x n
      have := sqnPositive _ e
      grind
    have := ih (by omega)
    have := sq_nonneg (a:=x n)
    grind

/-- Three parabolas 6t(1-t) on disjoint thirds of the longer segment.
    E is kinetic energy and B is weighted mass. Projections are on
    eigenmodes of the direct sum ordered by increasing eigenvalue. -/
structure Trials (v : Nat → R) (L : R) : Prop where
  long : 1 ≤ 2*L
  witness : ∃ (E B : Vec R → R) (proj : Nat → Vec R → R),
    (∀ i, Linear (proj i)) ∧
    (∀ x, Support x 3 → L*E x=36*normVec x 3 ∧ 2*L*normVec x 3 ≤ 5*B x) ∧
    ∀ i x, Support x 3 → (∀ j, j<i → proj j x=0) → B x ≤ v i*E x

theorem Trials.three (h : Trials v a) (i : Nat) (l : i<3) : 1 ≤ 384*v i := by
  obtain ⟨E,B,P,lin,s,r⟩ := h.witness
  obtain ⟨x,q,p,z⟩ := kernel P (fun j _ => lin j) l
  obtain ⟨eq,b⟩ := s x q
  have pos := normPos x q p
  have t := h.long
  have u := mul_le_mul_of_nonneg_right t (le_of_lt pos)
  have w := mul_le_mul_of_nonneg_left (r i x q z) (show 0 ≤ a by grind)
  have e : 0 < E x := (mul_lt_mul_iff_of_pos_left (show 0 < a by grind)).mp
    (by rw [eq]; grind)
  have y := mul_le_mul_of_nonneg_right t (le_of_lt e)
  apply (mul_le_mul_iff_of_pos_right e).mp
  have j := r i x q z
  grind

/-- The first Dirichlet coefficient is the Green diagonal integral
    divided by the length. Its comparison to the unweighted integral
    uses w ≤ K. -/
structure SpectrumData (K : R) (v : Nat → R) (φ : R → R) : Prop where
  positive : ∀ i, 0 < v i
  parts : ∃ a b s t : R, 0 < a ∧ 0 < b ∧ a+b=1 ∧
    (Trials v a ∨ Trials v b) ∧ 6*s ≤ K*a^2 ∧ 6*t ≤ K*b^2 ∧
    ∃ f, High.Expansion (High.coef v) f ∧ f 1 0=s+t ∧
      ∀ r, 0 ≤ r → φ r*f 0 r=r*f 1 r

theorem SpectrumData.spectrum (h : SpectrumData K v φ) (p : 0 < K) :
    High.Spectrum K v φ := by
  obtain ⟨a,b,s,t,u,w,l,v',x,y,f,e,r,d⟩ := h.parts
  refine High.spectrumOfProduct h.positive ?_ e ?_ d
  · rcases v' with l|l <;> exact l.three
  rw [r]
  have k : a^2+b^2 ≤ 1 := by
    have := mul_pos u w
    have q : (a+b)^2=(1:R)^2 := by rw [l]
    rw [show a^2+b^2=(a+b)^2-2*(a*b) by grind,q]
    grind
  have := mul_le_mul_of_nonneg_left k (le_of_lt p)
  grind

#print axioms SpectrumData.spectrum

end Bridge
