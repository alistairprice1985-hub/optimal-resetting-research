import DepthValue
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
namespace Depth
variable {qs : List R}

theorem prodMin (p : 0<d) (h : ∀z∈qs, d≤r-z ∨ d≤z-r) :
    d^(2*qs.length)≤prod qs r:=by
  induction qs with
  | nil =>rw [prod,List.length_nil,Nat.mul_zero,Semiring.pow_zero];exact le_refl _
  | cons z zs ih =>
    have i:=ih (fun a l=>h a (List.mem_cons.mpr (Or.inr l)))
    have t : d^2≤(r-z)^2:=by
      rcases h z (by simp) with a|a <;> have :=mulWeak (le_of_lt p) (le_of_lt p) a a <;>grind
    rw [prod,List.length_cons,show 2*(zs.length+1)=2+(2*zs.length) by omega,Semiring.pow_add]
    exact mulWeak sq_nonneg (le_of_lt (power_pos p _)) t i

def Visible (n : Nat) (δ : R) :=
  768*10^44*(n:R)^2*(32*(n:R)^2)^n*δ<1

theorem lift (pd : 0<d) (v : Visible n δ) (q : 10^44*t*(n:R)^2=1)
    (p : (n:R)^2*d=t) : 768*(32*t)^n*δ<t*d^n := by
  unfold Visible at v
  have h : (32*t)^n=(32*(n:R)^2)^n*d^n:=by
    rw [←CommSemiring.mul_pow,Semiring.mul_assoc,p]
  have p₀ : 0<(n:R)^2:=by
    have :=sq_nonneg (a:=(n:R));by_cases l : (n:R)^2=0
    · rw [l] at q;grind
    grind
  apply (mul_lt_mul_iff_of_pos_left (show 0<10^44*(n:R)^2 by grind)).mp
  have :=mul_lt_mul_of_pos_right v (power_pos pd n)
  have :=congrArg (fun b=>b*d^n) q
  rw [h]
  grind (ematch := 0)

theorem raised (pd : 0<d) (pb : 0<b) (pB : 0<B) (pt : 0<t)
    (i : B=b*f a) (v : Visible n δ)
    (q : 10^44*t*(n:R)^2=1) (p : (n:R)^2*d=t)
    (count : n=2*qs.length) (h : ∀z∈qs,d≤r-z ∨ d≤z-r)
    (w : Control b B t x y qs f) (left : x<r) (right : r<y) : (1+δ)*f a<f r:=by
  subst n
  have l:=mul_lt_mul_of_pos_left (lift pd v q p) pB
  have j:=mul_le_mul_of_nonneg_left (prodMin pd h) (le_of_lt (mul_pos pB pt))
  have z:=w r left right
  apply (mul_lt_mul_iff_of_pos_left
    (mul_pos (show 0<768*(32*t)^(2*qs.length) from
      mul_pos (by grind) (power_pos (by grind) _)) pb)).mp
  rw [i] at l j z
  grind (ematch := 0)
#print axioms raised
end Depth

end Optical.Taper
