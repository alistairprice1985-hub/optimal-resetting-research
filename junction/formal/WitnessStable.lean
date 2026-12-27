import WitnessBound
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
abbrev SeqR (R : Type) := Nat → R
variable {f g h : SeqR R}

def conv (f g : SeqR R) (n : Nat) :=
  partialSum (fun i => f i*g (n-i)) (n+1)

def Small (f : SeqR R) (N : Nat) (B : R) := ∀ i, i≤N → Abs (f i) B

/-- Bound the constant and every positive-order tail simultaneously.
    The diagonal dominates the tail by at least 1/4. -/
structure Stable (f : SeqR R) (N : Nat) : Prop where
  value : f 0 ≤ 2
  tail : ∃ v : SeqR R,
    (∀ i, i<N → Abs (f (i+1)) (v i)) ∧
    ∀ n, n≤N → 0 ≤ partialSum v n ∧
      4*partialSum v n+1 ≤ 4*f 0

theorem Stable.pos (p : Stable f N) : 0 < f 0 := by
  obtain ⟨v,e,w⟩ := p.tail
  have := w 0 (by omega)
  grind

theorem Stable.bound (p : Stable f N) (_bn : 0 ≤ B) (l : n≤N)
    (h : ∀ i, i<n → Abs (g i) B) :
    ∃ t : R, 0 ≤ t ∧ 4*t+1 ≤ 4*f 0 ∧
      Abs (conv f g n-f 0*g n) (t*B) := by
  obtain ⟨v,a,b⟩ := p.tail
  obtain ⟨q,e⟩ := b n l
  refine ⟨_,q,e,?_⟩
  have w : Abs (partialSum (fun i => f (i+1)*g (n-(i+1))) n)
      (partialSum (fun i => v i*B) n) :=
    sumAbs (fun i hi => (a i (by omega)).mul (h _ (by omega)))
  rw [sum_mul] at w
  unfold conv
  rw [split]
  exact w.rewrite (by grind) rfl

theorem Stable.forward (p : Stable f N) (h : Small g N B) : Small (conv f g) N (4*B) := by
  intro i hi
  have b := (h 0 (by omega)).nn
  obtain ⟨t,q,e,a⟩ := p.bound b hi (g:=g) (fun j l => h j (by omega))
  have u := a.flip ((h _ hi).scale (le_of_lt p.pos))
  have v := p.value
  have w := mul_le_mul_of_nonneg_right (show t+f 0 ≤ 4 by grind) b
  exact u.up (by grind)

theorem Stable.solve (p : Stable f N) (h : Small (conv f g) N B) : Small g N (4*B) := by
  have b := (h 0 (by omega)).nn
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨t,q,e,a⟩ := p.bound (show 0 ≤ 4*B by grind) hi (g:=g)
      (fun j l => ih j l (by omega))
    have u := ((h i hi).sub a).rewrite (y:=f 0*g i) (by grind) rfl
    have w := mul_le_mul_of_nonneg_right e b
    exact (u.up (show B+t*(4*B) ≤ f 0*(4*B) by grind)).drop p.pos

theorem Stable.cut (p : Stable f N) (l : n≤N) : Stable f n := by
  obtain ⟨v,e,h⟩ := p.tail
  exact ⟨p.value,v,fun i hi => e i (by omega),fun i hi => h i (by omega)⟩

theorem Small.cut (p : Small f N B) (l : n≤N) : Small f n B :=
  fun i hi => p i (by omega)

theorem Small.up (p : Small f N B) (h : B≤D) : Small f N D :=
  fun i hi => (p i hi).up h

theorem geom (p : 0 ≤ t) (h : 3*t≤2) (n : Nat) :
    0 ≤ partialSum (fun i => t^i) n ∧ partialSum (fun i => t^i) n ≤ 3 := by
  induction n with
  | zero => rw [partialSum]; grind
  | succ n ih =>
    have v := mul_nonneg p ih.1
    have l := mul_le_mul_of_nonneg_left ih.2 p
    rw [split]
    simp only [Semiring.pow_succ,Semiring.pow_zero,sum_mul]
    grind

#print axioms Stable.solve

end Witness
