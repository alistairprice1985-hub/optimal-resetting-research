import PrismTame
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof Moments Witness
variable [Euclidean R] {f₁ f₂ g₁ g₂ h₁ : SeqR R}

theorem Tame.off (p : Tame f₁ N) (b : 0≤B) (l : n≤N)
    (h : ∀ i,i<n → Abs (g₁ i) (4*B)) :
    Abs (conv f₁ g₁ n-f₁ 0*g₁ n) B := by
  obtain ⟨v,a,c⟩ := p.tail
  have e := (c n l).2
  have w : Abs (Moments.partialSum (fun i => f₁ (i+1)*g₁ (n-(i+1))) n)
      (Moments.partialSum (fun i => v i*(4*B)) n) :=
    sumAbs (fun i hi => (a i (by omega)).mul (h _ (by omega)))
  rw [sum_mul] at w
  have := mul_le_mul_of_nonneg_right e b
  unfold conv
  rw [split]
  exact (w.up (show Moments.partialSum v n*(4*B)≤B by grind)).rewrite (by grind) rfl

theorem joint (a : Tame f₁ N) (b : Tame f₂ N)
    (p : ∀ i,i≤N → 0≤g₁ i) (q : ∀ i,i≤N → 0≤g₂ i)
    (l : Small (fun i => conv f₁ g₁ i+conv f₂ g₂ i) N B) :
    Small g₁ N (4*B) ∧ Small g₂ N (4*B) := by
  have h := (l 0 (by omega)).nn
  have j (i : Nat) : i≤N → Abs (g₁ i) (4*B) ∧ Abs (g₂ i) (4*B) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have y := p i hi
      have z := q i hi
      have d := a.off (g₁:=g₁) h hi (fun j r => (ih j r (by omega)).1)
      have e := b.off (g₁:=g₂) h hi (fun j r => (ih j r (by omega)).2)
      have := mul_le_mul_of_nonneg_right a.value.1 y
      have := mul_le_mul_of_nonneg_right b.value.1 z
      have w : conv f₁ g₁ i+conv f₂ g₂ i≤B := (l i hi).2
      unfold Abs at d e
      exact ⟨Abs.ofNonneg y (by grind),Abs.ofNonneg z (by grind)⟩
  exact ⟨fun i hi => (j i hi).1,fun i hi => (j i hi).2⟩

theorem smallProduct (p : Small f₁ N 1) (q : Small g₁ N B) :
    Small (conv f₁ g₁) N (((N+1:Nat):R)*B) := by
  intro i hi
  have j : Abs (conv f₁ g₁ i) (Moments.partialSum (fun _ => 1*B) (i+1)) :=
    sumAbs (fun k e => (p k (by omega)).mul (q _ (by omega)))
  rw [sumConstant,Semiring.one_mul] at j
  apply j.up
  apply mul_le_mul_of_nonneg_right _ (q 0 (by omega)).nn
  have u := Moments.cast_nn (R:=R) (N-i)
  have b := Semiring.natCast_add (α:=R) (i+1) (N-i)
  rw [show i+1+(N-i)=N+1 by omega] at b; grind

#print axioms joint

end Prism
