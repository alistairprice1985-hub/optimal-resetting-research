import TaperDelta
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

variable {ε H₁ H₂ : R}
/-- The low-rate comparison loses only a multiple of ε in relative
    admittance. There is no small-rate singularity in the bound. -/
theorem lowLoss (i : 0≤x) (j : 0≤s) (k : 0≤v) (l : 0≤a)
    (m : v≤4*s) (n : 0≤ε) (o : 4*ε≤1)
    (p : 1≤2*u) (q : u≤2)
    (f : x*u-ε*x≤H₁) (g : x-ε*x≤H₂) :
    -(5*ε)*(x*(s+x*a)) ≤ poly s v a H₁ H₂-poly s v a (x*u) x := by
  have h := mul_le_mul_of_nonneg_left (show 0≤u-ε by grind) i
  have j' := mul_le_mul_of_nonneg_left (show 0≤1-ε by grind) i
  have w :=polyMono j k l (show 0≤x*u-ε*x by grind)
    (show 0≤x-ε*x by grind) f g
  have r := mul_le_mul_of_nonneg_left m (mul_nonneg n i)
  have t := mul_le_mul_of_nonneg_left q (mul_nonneg (mul_nonneg n l) (sq_nonneg (a:=x)))
  have b := mul_nonneg (mul_nonneg n l) (sq_nonneg (a:=x))
  have c := mul_nonneg l (sq_nonneg (a:=ε*x))
  unfold poly at w ⊢
  grind

theorem lowBound (i : 1<x) (j : 0<s) (k : 0≤v) (l : 0≤a)
    (m : v≤4*s) (n : 0≤ε) (o : 4*ε≤1)
    (p : 1≤2*u) (q : u≤2)
    (f : (x-1)*u-ε*(x-1)≤H₁) (g : x-1-ε*(x-1)≤H₂)
    (gp : -1<y) (d : 5*ε≤e*(1+y)) :
    -e≤error y x s v a ((x-1)*u) H₁ H₂ := by
  have r:=bottomPos gp i j l
  apply (mul_le_mul_iff_of_pos_right r).mp
  rw [errorEq r]
  have h : 0≤x-1 := by grind
  have b :=mul_nonneg h l
  have w :=mul_le_mul_of_nonneg_right d (mul_nonneg h
    (show 0≤s+(x-1)*a by grind))
  have :=lowLoss h (le_of_lt j) k l m n o p q f g
  unfold bottom base change
  grind

theorem residualBound (i : 1<x) (j : 0<s) (k : 0≤v) (l : 0≤a)
    (m : v≤4*s) (n : 0≤ε) (o : 4*ε≤1)
    (p : -1≤2*((1+y)*w)) (q : (1+y)*w≤1)
    (f : (x-1)*(1+(1+y)*w)-ε*(x-1)≤H₁) (g : x-1-ε*(x-1)≤H₂)
    (gp : -1<y) (d : 5*ε≤e*(1+y)) :
    -e≤error y x s v a ((x-1)*(1+(1+y)*w)) H₁ H₂ :=
  lowBound i j k l m n o (by grind) (by grind) f g gp d

#print axioms lowBound

end Optical.Taper
