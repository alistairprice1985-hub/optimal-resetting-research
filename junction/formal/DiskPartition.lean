import DiskUpper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u : Nat → R} {m : Nat → R → R}

theorem positiveRoot (hc : CompleteUnit R) (pc : 0 < c) : ∃ x, 0 < x ∧ x^2=c := by
  by_cases k : 1 ≤ c
  · have t := mul_le_mul_of_nonneg_right k (show 0 ≤ c by grind)
    obtain ⟨v,l,_,e⟩ := Count.root_interval hc (zero_lt_one (R:=R)) k
      (by grind) (show c ≤ c^2 by grind)
    exact ⟨v,by grind,e⟩
  have t := mul_le_mul_of_nonneg_right (show c ≤ 1 by grind) (show 0 ≤ c by grind)
  obtain ⟨v,l,_,e⟩ := Count.root_interval hc pc (show c ≤ 1 by grind) (by grind)
    (show c ≤ (1:R)^2 by grind)
  exact ⟨v,by grind,e⟩

theorem scaledList (hc : CompleteUnit R) (hk : 0 < K)
    (p : Moments.Roots (Moments.Stationary m) n b u) :
    ∃ v, Count.Scaled u v n K ∧ ∀ i, i < n → 0 < v i := by
  have aux : ∀ i, ∃ x, i < n → 0 < x ∧ x^2=K*u i := by
    intro i
    by_cases l : i < n
    · obtain ⟨x,w,z⟩ := positiveRoot hc (mul_pos hk (p.range i l).1)
      exact ⟨x,fun _ => ⟨w,z⟩⟩
    exact ⟨0,fun q => False.elim (l q)⟩
  exact ⟨fun i => Classical.choose (aux i),fun i h => (Classical.choose_spec (aux i) h).2,
    fun i h => (Classical.choose_spec (aux i) h).1⟩

structure Selection (m : Nat → R → R) (K b a Z : R) (n : Nat) (u v : Nat → R) : Prop where
  root : Moments.Roots (Moments.Stationary m) n b u
  scale : Count.Scaled u v n K
  pos : ∀ i, i < n → 0 < v i
  band : Count.Band v n a Z

theorem splitList (hc : CompleteUnit R) (hk : 0 < K)
    (p : Moments.Roots (Moments.Stationary m) n b u) (hz : 0 < Z)
    (ht : 0 < t) (endp : K*b ≤ Z^2) :
    ∃ (i j : Nat) (u1 v1 u2 v2 : Nat → R),
      n=i+j ∧ Selection m K b 0 t i u1 v1 ∧ Selection m K b t Z j u2 v2 := by
  obtain ⟨i,l,before,after⟩ := Count.splitAt p hk t
  have lo : Moments.Roots (Moments.Stationary m) i b u :=
    ⟨fun j h => p.range j (by omega),fun w j q h => p.mono w j q (by omega),
      fun w j q h => p.vanish w j q (by omega)⟩
  have hi := Count.tailRoots p i
  obtain ⟨v1,s1,p1⟩ := scaledList hc hk lo
  obtain ⟨v2,s2,p2⟩ := scaledList hc hk hi
  refine ⟨i,n-i,u,v1,_,v2,by omega,⟨lo,s1,p1,?_⟩,⟨hi,s2,p2,?_⟩⟩
  · intro j h
    have a := p1 j h
    exact ⟨by grind,Count.ordered a ht (by rw [s1 j h]; have := before j h; grind)⟩
  intro j h
  have a := p2 j h
  refine ⟨Count.ordered ht a ?_,Count.ordered a hz ?_⟩
  · rw [s2 j h]
    exact after _ (by omega) (by omega)
  rw [s2 j h]
  exact le_trans (mul_le_mul_of_nonneg_left (hi.range j h).2 (by grind)) endp

#print axioms splitList

end DiskProof
