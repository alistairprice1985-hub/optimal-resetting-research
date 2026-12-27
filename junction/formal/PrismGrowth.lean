import PrismProfile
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

theorem Profile.step (p : Profile U) (hr : 0<r) (u : r*(U r).d≤4*(U r).v)
    (l : r≤s) (j : s≤t) (k : 8*(t-s)≤r) : (U t).v≤2*(U s).v := by
  have a := p.sign r hr
  have b := p.sign s (lt_of_lt_of_le hr l)
  have c := lt_of_lt_of_le hr (le_trans l j)
  have d := p.sign t c
  by_cases z : (U r).v=0
  · rw [p.zero r t hr c z]; grind
  have h := mul_le_mul_of_nonneg_left (p.trace r s t hr l j) (le_of_lt hr)
  have v := mul_le_mul_of_nonneg_left u (mul_nonneg (show 0≤t-s by grind) d)
  have w := mul_le_mul_of_nonneg_right k (mul_nonneg a d)
  apply (mul_le_mul_iff_of_pos_left (mul_pos hr (show 0<(U r).v by grind))).mp
  grind

theorem Profile.iter (p : Profile U) (hr : 0<r) (u : r*(U r).d≤4*(U r).v)
    (n : Nat) (ht : 0<t) (k : 8*(t-r)≤(n:R)*r) : (U t).v≤2^n*(U r).v := by
  induction n generalizing t with
  | zero =>
    rw [Semiring.natCast_zero] at k
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact p.mono _ _ ht (by grind)
  | succ n ih =>
    rw [Semiring.natCast_succ] at k
    by_cases h : 8*(t-r)≤r
    · have y : (U t).v≤2*(U r).v := by
        by_cases j : r≤t
        · exact p.step hr u (le_refl _) j h
        have := p.mono t r ht (by grind)
        have := p.sign r hr
        grind
      have q := ih hr (by have := mul_nonneg (Moments.cast_nn n) (le_of_lt hr); grind)
      rw [Semiring.pow_succ]
      grind
    let s := t-(8:R)⁻¹*r
    have d : 8*(t-s)=r := by
      unfold s; have := Field.mul_inv_cancel (a:=(8:R)) (by grind); grind
    have y := p.step hr u (s:=s) (t:=t) (by grind) (by grind) (by grind)
    have q := ih (t:=s) (by grind) (by grind)
    rw [Semiring.pow_succ]
    grind

def Radial (r : R) (U : R → Jet R) :=
  ∀ t,0<t → t≤9*r → 0≤(U t).v ∧ (U t).v≤2^64*(U r).v

theorem Profile.growth (p : Profile U) (hr : 0<r) (u : High.AtMost r a (U r)) (j : a≤4) :
    Radial r U := by
  intro t h l
  have g := le_trans u.2 (mul_le_mul_of_nonneg_right j u.1)
  refine ⟨p.sign t h,p.iter hr g 64 h ?_⟩
  have e : ((64:Nat):R)=64 := by grind
  rw [e]
  grind

end Prism
