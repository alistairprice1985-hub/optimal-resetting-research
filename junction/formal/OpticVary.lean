import OpticBank
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Brouwer
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
variable {F : (Nat → R) → Stage R} {m : Nat}
variable {a b : (Nat → R) → R} {f g : (Nat → R) → C R}
namespace Bank
theorem advance (p : Bank n A m F) (i : 0≤y) (j : y≤1) (l : Scalar n A a) :
    Scalar n A (fun X => (F X).advance m y (a X)) := by
  have r := (Scalar.const y).mul (p.next.rate i j)
  refine l.mul (((Scalar.const 1).sub (p.coeff.pow 2)).mul
    ((((Scalar.const 1).add (p.coeff.mul r)).pow 2).inv ?_))
  intro X t
  have q := (p.good X t).step.mixCap i j i j
  have u := normSides (F X).coeff
  have h := (p.good X t).tiny
  have := mul_nonneg (show 0≤1+(F X).coeff by grind) (show 0≤1+2*(y*(F X).next.rate m y) by grind)
  have := mul_nonneg (show 0≤1-(F X).coeff by grind) (show 0≤1-2*(y*(F X).next.rate m y) by grind)
  have z := square (show 0<1+(F X).coeff*(y*(F X).next.rate m y) by grind)
  intro e;rw [e] at z;grind
theorem finish (p : Bank n A m F) (i : 0≤y) (j : y≤1) (l : Scalar n A a) (k : Nat) :
    Scalar n A (fun X => (F X).finish m y k (a X)) := by
  induction k generalizing F a with
  | zero =>
    have h := (Scalar.const 1).add (p.rate i j)
    exact (l.mul h).mul h
  | succ k ih => exact (Scalar.const y).mul (ih p.next (p.advance i j l))
theorem span (p : Bank n A m F) (i : 0≤y) (j : y≤1) (e : t*y=1) (l : Scalar n A a)
    (h : ∀ X,A X → Forward (a X) ((F X).budget m)) (k : Nat) :
    Scalar n A (fun X => (F X).span m y t k (a X)) := by
  induction k generalizing F a with
  | zero => exact Scalar.const 0
  | succ k ih =>
    have q := (Scalar.const y).mul (p.next.rate i j)
    have A1 := p.advance i j l
    have A2 (X) (t : A X) := (p.good X t).push i j (h X t)
    have v := ((Scalar.const 2).mul A1).mul ((Scalar.const 1).add q)
    have g := v.mul ((Scalar.const 1).add ((Scalar.const t).mul q))
    refine ((Scalar.const (t-1)).mul (g.inv ?_)).add ((Scalar.const t).mul (ih p.next A1 A2))
    intro X t0
    have r := (p.good X t0).step.mixCap i j i j
    have d := (p.good X t0).step.rateCap i j
    have u : 0<1+t*(y*(F X).next.rate m y) := by rw [←Semiring.mul_assoc,e];grind
    have b := mul_pos (mul_pos (show 0<2*(F X).advance m y (a X) by have := (A2 X t0).pos;grind)
      (show 0<1+y*(F X).next.rate m y by grind)) u
    intro m;rw [m] at b;grind
theorem firstScalar (p : Bank n A m (fun X => grid (P X) m)) (i : 0≤y) (j : y≤1)
    (h : Scalar n A (fun X => P X 0)) (d : R) : Scalar n A (fun X => first (P X) m d y) := by
  refine ((Scalar.const d).mul ((Scalar.const 1).add h)).mul
    ((((Scalar.const 1).add (p.rate i j)).pow 2).inv ?_)
  intro X t
  have q := (p.good X t).rateCap i j
  have z := square (show 0<1+(grid (P X) m).rate m y by grind)
  intro e;rw [e] at z;grind
end Bank
#print axioms Bank.span
end Optical
