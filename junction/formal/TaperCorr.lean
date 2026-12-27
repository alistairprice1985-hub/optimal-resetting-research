import TaperMeasure
import TaperAxis
import TaperAccount
import OpticJoinFinal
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

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

def adjust (b c d t : R) (n : Nat) (C S Y : R → R → R)
    (H : (Nat → R) → R → R) (G : R → R) (p : Nat → R) (y : R) :=
  let r := rate t d y
  let x := axis d y
  error y x (S r 1) (vertical b c C Y r) (joint b c S Y r)
    ((x-1)*(1+(1+y)*read p (2*n) y)) (H p r) (G r)

variable {Ω : (Nat → R) → Prop}
theorem continuousRead {P : (Nat → R) → Nat → R} (m : Nat) (y : R)
    (h : ∀ i, i<m → Scalar n Ω (fun p => P p i)) :
    Scalar n Ω (fun p => read (P p) m y) := by
  induction m generalizing P with
  | zero =>
    simp only [readZero];exact Scalar.const _
  | succ m ih =>
    simp only [readStep]
    exact (h 0 (Nat.zero_lt_succ _)).add ((Scalar.const y).mul
      (ih (P:=fun p => drop (P p)) (fun i hi => h (i+1) (by omega))))

theorem continuousError {H : (Nat → R) → R} (i : Scalar n Ω H)
    (x y s v a k : R) :
    Scalar n Ω (fun p => error y x s v a ((x-1)*(1+(1+y)*read p n y)) (H p) k) := by
  have u : Scalar n Ω (fun p => read p n y) :=
    continuousRead (P:=fun p => p) n y (fun r hr => Scalar.coord r hr)
  have w := (Scalar.const (x-1)).mul ((Scalar.const 1).add ((Scalar.const (1+y)).mul u))
  have l {f : (Nat → R) → R} (h : Scalar n Ω f) (k : R) :
      Scalar n Ω (fun p => poly s v a (f p) k) :=
    (((Scalar.const s).mul h).add (Scalar.const (v*k))).add (((Scalar.const a).mul h).mul (Scalar.const k))
  exact ((l i k).sub (l w (x-1))).mul (Scalar.const _)

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}
theorem continuousAdjust (hc : CompleteUnit R) (en : B*t*d^2=1) (i : 0<B)
    (h : ∀ y : R, patch y → band d n y)
    (F₁ : Join.Family G₀ 1 X B K) (A₂ : R → R)
    (C S Y : R → R → R) (b c : R) :
    Pointwise (2*n) (Deck (2*n) (64*z)) patch (adjust b c d t n C S Y F₁.Y A₂) := by
  intro y v
  have s := insideAxis G₀.setup.dp (h y v)
  have a := F₁.scalar hc (le_of_lt (s.positive en i)) (le_of_lt s.range)
    (by have :=s.eq en;grind)
  exact continuousError a _ _ _ _ _ _

#print axioms continuousAdjust

end Optical.Taper
