import OpticCart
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
structure Bank (n : Nat) (A : (Nat → R) → Prop) (m : Nat) (F : (Nat → R) → Stage R) : Prop where
  good : ∀ X,A X → (F X).Good m
  left : ∀ i, Scalar n A (fun X => (F X).P i)
  right : ∀ i, Scalar n A (fun X => (F X).Q i)
  head : Scalar n A (fun X => (F X).d)

namespace Bank
theorem coeff (p : Bank n A m F) : Scalar n A (fun X => (F X).coeff) :=
  (p.left 0).mul (p.head.inv (by intro X z;have := (p.good X z).floor;grind))
theorem next (p : Bank n A m F) : Bank n A m (fun X => (F X).next) :=
  ⟨fun X z => (p.good X z).step,
    fun i => (p.left (i+1)).sub (p.coeff.mul (p.right i)),
    fun i => (p.right i).sub (p.coeff.mul (p.left (i+1))),
    p.head.sub (p.coeff.mul (p.left 0))⟩
theorem exit (p : Bank n A m F) (k : Nat) : Bank n A m (fun X => (F X).exit k) := by
  induction k generalizing F with
  | zero => exact p
  | succ _ ih => exact ih p.next
theorem reflect (p : Bank n A m F) (l : mag z≤1) : Cart n A (fun X => (F X).reflect m z) :=
  (Cart.val p.left (m+1) z).quot ((Cart.scalar p.head).add
    ((Cart.const z).mul (Cart.val p.right (m+1) z))) (fun X t => (p.good X t).dPos l)
theorem rate (p : Bank n A m F) (i : 0≤y) (j : y≤1) :
    Scalar n A (fun X => (F X).rate m y) :=
  (p.reflect (z:=real y) (by rw [magReal i];exact j)).re
theorem path (p : Bank n A m F) (l : mag z≤1) (h : Cart n A f) (r : ∀ X,A X → mag (f X)≤1)
    (k : Nat) : Cart n A (fun X => (F X).path k z (f X)) := by
  induction k generalizing F with
  | zero => exact h
  | succ k ih =>
    have t := (Cart.const z).mul (ih p.next)
    have c := Cart.scalar p.coeff
    exact (c.add t).quot ((Cart.const (real 1)).add (c.mul t)) (fun X s =>
      dPos (p.good X s).tiny (le_trans (cprod l ((p.good X s).step.disk l k (r X s))) (by grind)))
theorem seed (h : ∀ i,Scalar n A (fun X => P X i)) (p : ∀ X,A X → Plan (P X) m d y) :
    Bank n A m (fun X => grid (P X) m) := by
  have q (i : Nat) : Scalar n A (fun X => truncate (drop (P X)) m i) := by
    by_cases k : i<m
    · simp only [truncate,if_pos k];exact h (i+1)
    simp only [truncate,if_neg k];exact Scalar.const 0
  refine ⟨fun X s => (p X s).good,?_,q,(Scalar.const 2).mul ((Scalar.const 1).add (h 0))⟩
  intro i
  cases i with
  | zero => exact Scalar.const 0
  | succ i => exact (q i).neg
end Bank
#print axioms Bank.path
end Optical
