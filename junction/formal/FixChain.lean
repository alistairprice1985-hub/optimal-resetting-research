import TaperNodes
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}


namespace Contact
/-- Adjacent duplicate nodes. Distinctness between pairs is unnecessary. -/
def Pairs (τ : Nat → R) (n : Nat) :=
  ∃ k, n=2*k ∧ ∀ i, i<k → τ (2*i)=τ (2*i+1)

theorem sign (h : Pairs τ n) (y : R) :
    0≤chain τ n y ∧ (chain τ n y=0 ↔ ∃ i, i<n ∧ y=τ i) := by
  obtain ⟨k,rfl,s⟩ := h
  induction k generalizing τ with
  | zero =>
    rw [show 2*0=0 by omega,chain]
    exact ⟨zero_le_one,by constructor; intro h; have := zero_lt_one (R:=R); grind; rintro ⟨i,j,_⟩; omega⟩
  | succ k ih =>
    have eq : τ 0=τ 1 := s 0 (by omega)
    obtain ⟨a,b⟩ := ih (τ:=drop (drop τ)) (by
      intro i l
      have v := s (i+1) (by omega)
      rw [show 2*(i+1)=2*i+1+1 by omega] at v
      exact v)
    rw [show 2*(k+1)=2*k+1+1 by omega,chain,chain,show drop τ 0=τ 0 from eq.symm,
      ←Semiring.mul_assoc]
    refine ⟨mul_nonneg (by have := sq_nonneg (a:=y-τ 0);grind) a,?_⟩
    constructor
    · intro h
      by_cases e : y=τ 0
      · exact ⟨0,by omega,e⟩
      have l : chain (drop (drop τ)) (2*k) y=0 := by grind
      obtain ⟨i,j,v⟩ := b.mp l
      exact ⟨i+1+1,by omega,v⟩
    rintro ⟨i,j,v⟩
    cases i with
    | zero => rw [v]; grind
    | succ i =>
      cases i with
      | zero => rw [v,eq]; grind
      | succ i => rw [b.mpr ⟨i,by omega,v⟩,Semiring.mul_zero]

theorem norm_lower (nodes : Nodes S δ τ n) (d : 8*δ≤1) (p : 1≤4*norm y) :
    1≤(8:R)^n*norm (chain τ n y) := by
  induction n generalizing τ with
  | zero =>
    rw [Semiring.pow_zero,chain,normPos zero_le_one,Semiring.one_mul]
    exact le_refl _
  | succ n ih =>
    have u := triangle (y-τ 0) (τ 0)
    rw [show y-τ 0+τ 0=y by grind] at u
    have h : 1≤8*norm (y-τ 0) := by have := nodes.head.2;grind
    rw [Semiring.pow_succ,chain,normMul]
    have l := ih nodes.tail
    have := mul_le_mul_of_nonneg_right h (show 0≤(8:R)^n*norm (chain (drop τ) n y) by grind)
    grind

theorem lower (nodes : Nodes S δ τ n) (h : Pairs τ n) (hn : 2≤n)
    (p : 1≤4*norm y) : 1≤(8:R)^n*chain τ n y := by
  have d : 8*δ≤1 := by
    obtain ⟨j,jj⟩ : ∃ j, n=j+1+1 := ⟨n-2,by omega⟩
    have u := nodes.small
    rw [jj,Semiring.natCast_succ,Semiring.natCast_succ] at u
    have := mul_nonneg nodes.left (cast_nn (R:=R) j)
    grind
  have := norm_lower nodes d p
  rw [normPos (sign h y).1] at this; exact this

#print axioms lower
end Contact
end Optical.Taper
