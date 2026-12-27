import BernBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}


/-- Jensen's inequality for the square, with a pointwise majorant. -/
theorem jensen (p : 0≤y) (q : y≤1)
    (l : ∀ i, i≤n → (f i-c)^2 ≤ g i) :
    (B f n y-c)^2 ≤ B g n y := by
  induction n generalizing f g with
  | zero => exact l 0 (by omega)
  | succ n ih =>
    have u := ih (f:=f) (g:=g) (fun i h => l i (by omega))
    have v := ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun i h => l _ (by omega))
    have s : 0≤1-y := by grind
    have := mul_le_mul_of_nonneg_left u s
    have := mul_le_mul_of_nonneg_left v p
    have := mul_nonneg (mul_nonneg p s)
      (sq_nonneg (a:= B f n y-B (fun i => f (i+1)) n y))
    simp only [B]; grind

/-- Second moment around an arbitrary offset, derived from the two child tables. -/
theorem moment (n : Nat) (a t y : R) :
    B (fun i => (a*(i:R)-t)^2) n y =
      (a*(n:R)*y-t)^2 + (n:R)*a^2*y*(1-y) := by
  induction n generalizing t with
  | zero => rw [B, Semiring.natCast_zero]; grind
  | succ n ih =>
    rw [B, ih, show (fun i : Nat => (a*((i+1:Nat):R)-t)^2)=
      (fun i : Nat => (a*(i:R)-(t-a))^2) by funext; rw [Semiring.natCast_succ]; grind,
      ih, Semiring.natCast_succ]
    grind

theorem error (p : 0≤y) (q : y≤1)
    (l : ∀ i, i≤n → (f i-c)^2 ≤ (a*(i:R)-t)^2)
    (center : a*(n:R)*y=t) :
    4*(B f n y-c)^2 ≤ (n:R)*a^2 := by
  have w := jensen (g:=fun i => (a*(i:R)-t)^2) p q l
  rw [moment,center] at w
  have := mul_nonneg (mul_nonneg (cast_nn (R:=R) n) (sq_nonneg (a:=a))) (sq_nonneg (a:=1-2*y))
  grind

theorem castLe (h : n≤m) : (n:R)≤(m:R) := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [Semiring.natCast_succ]; grind

theorem increments (p : Segment w X K) (u : 0≤x) (v : x≤y) (s : y≤X) :
    y-x ≤ I w y-I w x ∧ I w y-I w x ≤ (y-x)*K := by
  have a := (Pr.primitive p.speed.variation p.complete).increment (x:=1) (y:=K) p.complete u v s
    (by
      intro t l r
      have q : Inside X t := ⟨le_trans u l, le_trans r s⟩
      exact ⟨p.speed.floor t q, p.upper t q⟩)
  grind

theorem lipSq (p : Segment w X K) (l : Inside X x) (r : Inside X y) :
    (I w x-I w y)^2 ≤ (K*x-K*y)^2 := by
  have h {a b : R} (i : Inside X a) (j : Inside X b) (v : a≤b) :
      (I w b-I w a)^2≤(K*b-K*a)^2 := by
    have z := increments p i.1 v j.2
    have := mul_nonneg (show 0≤(b-a)*K-(I w b-I w a) by grind)
      (show 0≤(b-a)*K+(I w b-I w a) by grind)
    grind
  rcases (show x≤y ∨ y≤x from le_total) with a|a
  · have := h l r a; grind
  exact h r l a

end Bern

