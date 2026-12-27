import TaperCancellation
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

theorem atZero (n : Nat) (y : R) : chain (fun _ => 0) n y=y^n := by
  induction n with
  | zero => rw [chain,Semiring.pow_zero]
  | succ n ih =>
    rw [chain,Semiring.pow_succ,show drop (fun _ => (0:R))=(fun _ => 0) from rfl,ih];grind

structure Base (S : R → Prop) (n : Nat) (z : R) (g : R → R) (p : Nat → R) : Prop where
  good : Deck (2*n) (32*z) p
  low : ∀ y,S y → z*norm (y^n)≤8*(g y-read p (2*n) y)
  upper : ∀ y,S y → 0≤y →
    (1-y)^2*(g y-read p (2*n) y)≤y^n*(z*(6+8*(n:R)))

theorem makeBase (w : Window S δ n D d t h) (m : FieldData S δ n f q F G b α h)
    (l : S 0) (i : 2≤n) (a₀ : ∃ k,n=2*k) :
    ∃ p,Base S n (t*α) (ideal d b t f q F G) p := by
  obtain ⟨k,rfl⟩:=a₀
  obtain ⟨u,e,l₀⟩:=m.normalized w
  have v:=mul_pos w.price (show 0<α by have :=m.pos;grind)
  have j : Nodes S δ (fun _ => 0) (2*k):=
    ⟨w.radius,w.small,fun _ _ => ⟨l,by rw [normPos (le_refl _)];exact w.radius⟩⟩
  obtain ⟨p,p₀,p₁,t₀⟩:=blueprintTwo (by omega : 0<k)
    (fun _ sy => le_of_lt (w.real _ sy).2.1) j e (by have :=w.cap;grind) v
  have pos (y : R) : 0≤y^(2*k) := by
    rw [show 2*k=k+k by omega,Semiring.pow_add]
    have :=sq_nonneg (a:=y^k);grind
  refine ⟨p,⟨p₀,p₁⟩,?_,?_⟩
  · intro y s₀
    obtain ⟨X,x,_,a⟩:=t₀ y s₀
    have :=w.real y s₀
    rw [atZero] at a
    rw [normPos (pos y)]
    exact (excess (by grind : 0<1-y) (by grind) (pos y) v x
      ((m.divideMain w s₀ (l₀ y s₀)).trans a)).1
  intro y s₀ r
  obtain ⟨X,_,x,a⟩:=t₀ y s₀
  rw [atZero] at a
  have :=(m.divideMain w s₀ (l₀ y s₀)).trans a
  unfold lessY at this
  have :=mul_le_mul_of_nonneg_left (x r) (pos y)
  grind (ematch := 0)

#print axioms makeBase
end Fine

end Optical.Taper
