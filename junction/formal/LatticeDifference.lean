import LatticePower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem finiteTail (a : mag u≤x) (b : mag v≤x) (q : x<1)
    (l : mag (u-v)≤δ) (h : 2*m≤N) (p : Nat → R) (k : Nat) :
    (1-x)*mag ((valP p (N+1+k) u-valP p (N+1) u)-
      (valP p (N+1+k) v-valP p (N+1) v))≤2*x^m*δ*cost p (N+1+k) := by
  have c := le_trans (magNN _) a
  have d := le_trans (magNN _) l
  have e : 0≤1-x := by grind
  induction k with
  | zero =>
    rw [Nat.add_zero,show ∀ s t:C R,s-s-(t-t)=real 0 by
      intros;apply Bridge.ext <;> simp <;> grind,magReal (le_refl _)]
    have := mul_nonneg (High.pow_nn c m) (mul_nonneg d (costNN p (N+1)));grind
  | succ k ih =>
    let i := N+1+k
    have y := monomial a b q l (N:=N+k) (m:=m) (by omega)
    rw [show N+k+1=i by unfold i;omega] at y
    have z := mul_le_mul_of_nonneg_right y (normNN (p i))
    have t := mul_le_mul_of_nonneg_left (magAdd
      ((valP p i u-valP p (N+1) u)-(valP p i v-valP p (N+1) v))
      ((pow u i-pow v i)*real (p i))) e
    rw [magMul] at t
    rw [←Nat.add_assoc,evalStep p u i,evalStep p v i,costStep p i,
      show ∀ s t A B:C R,s+pow u i*real (p i)-A-(t+pow v i*real (p i)-B)=
        (s-A-(t-B))+(pow u i-pow v i)*real (p i) by
        intros;apply Bridge.ext <;> simp <;> grind]
    unfold norm at z ⊢;unfold i at *;grind

theorem limitTail (hc : CompleteUnit R) (a : mag u≤x) (b : mag v≤x) (q : x<1)
    (l : mag (u-v)≤δ) (h : 2*m≤N) (p : Nat → R) (y : 0<B)
    (j : ∀ n,cost p n≤B)
    (i : ∀ n,mag (U-valP p n u)≤B*(mag u)^n)
    (g : ∀ n,mag (V-valP p n v)≤B*(mag v)^n) :
    (1-x)*mag ((U-valP p (N+1) u)-(V-valP p (N+1) v))≤2*x^m*δ*B := by
  have c := le_trans (magNN _) a
  have d := le_trans (magNN _) l
  have e : 0<1-x := by grind
  by_cases t : 2*x^m*δ*B<(1-x)*mag ((U-valP p (N+1) u)-(V-valP p (N+1) v))
  · obtain ⟨k,k'⟩ := vanishPow hc c q (mul_pos (show 0<2*B by grind) e)
      (show 0<(1-x)*mag ((U-valP p (N+1) u)-(V-valP p (N+1) v))-2*x^m*δ*B by grind) (N+1)
    let s := N+1+k
    have u' := le_trans (i s) (mul_le_mul_of_nonneg_left (powWeak (magNN _) a s) (le_of_lt y))
    have v' := le_trans (g s) (mul_le_mul_of_nonneg_left (powWeak (magNN _) b s) (le_of_lt y))
    have z := le_trans (finiteTail a b q l h p k) (mul_le_mul_of_nonneg_left (j s)
      (show 0≤2*x^m*δ by have := mul_nonneg (High.pow_nn c m) d;grind))
    have t' := le_trans (magSub _ _) (show mag (U-valP p s u)+mag (V-valP p s v)≤2*B*x^s by grind)
    have r := mul_le_mul_of_nonneg_left (cnorm t' (le_refl
      (mag ((valP p s u-valP p (N+1) u)-(valP p s v-valP p (N+1) v))))) (le_of_lt e)
    rw [show ∀ a b c d:C R,U-a-(V-b)+(a-c-(b-d))=U-c-(V-d) by
      intros;apply Bridge.ext <;> simp <;> grind] at r
    unfold s at *;grind
  grind

#print axioms limitTail

end Optical.Lattice
