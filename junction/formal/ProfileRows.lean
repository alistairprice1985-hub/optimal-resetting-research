import ProfileTile
import OpticJoinFinal
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y K : R} {n k j i m : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Brouwer

namespace Cells
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
  {F : (Nat → R) → Stage R} {a₁ b₁ c₁ T U₁ : (Nat → R) → R}
  {f g : R → R} {V₁ : (Nat → R) → R → R}


/-- Vary the upper limit through an arbitrary scalar function. After clipping to
    the head length, the remaining integral is again of this form. -/
theorem rowsScalar (hc : CompleteUnit R) (hx : 0<X) (g : 0<B)
    (i : 0<y) (j : y≤1) (e : t*y=1) (k : Nat)
    (xp : 0<x) (b : Bank n A m F) (a' : Scalar n A a₁)
    (h : ∀ p, A p → Forward (a₁ p) ((F p).budget m))
    (s : Scalar n A T) (l : ∀ p, A p → Inside X (T p))
    (z : ∀ p, A p → ∀ J ∈ rows (F p) m y t x (a₁ p) k, Good J)
    (u : ∀ p, A p → Reg (T p) (profile B (rows (F p) m y t x (a₁ p) k))) :
    Scalar n A (fun p => I (profile B (rows (F p) m y t x (a₁ p) k)) (T p)) := by
  induction k generalizing F a₁ x T with
  | zero =>
    exact same (fun p v => constant hc (l p v).1 (B*1024)) (s.mul (Scalar.const (B*1024)))
  | succ k ih =>
    let a := fun p => (F p).advance m y (a₁ p)
    let q := fun p => y*(F p).next.rate m y
    let H := fun p => design (x*a p) (q p) t
    let D := fun p => rows (F p).next m y t (x*y) (a p) k
    let S := fun p => cut (T p) (H p).len
    have yp := le_of_lt i
    have q' : Scalar n A q := (Scalar.const y).mul (b.next.rate yp j)
    have v : Scalar n A a := b.advance yp j a'
    have d := (Scalar.const x).mul v
    have f (p) (r : A p) : Forward (a p) ((F p).next.budget m) :=
      (b.good p r).push yp j (h p r)
    have w (p) (r : A p) : 0<x*a p := mul_pos xp (f p r).pos
    have bq (p) (r : A p) : 0<1+q p := by
      have := (b.good p r).step.mixCap yp j yp j
      unfold q; grind
    have tq (p) (r : A p) : 0<1+t*q p := by
      have := (b.good p r).step.rateCap yp j
      unfold q; rw [←Semiring.mul_assoc,e]; grind
    have ok (p) (r : A p) : Good (H p) := z p r _ (List.mem_cons.mpr (Or.inl rfl))
    have sl : Scalar n A S := cut_scalar s (lengthScalar d q' w bq tq)
    have bnd (p) (r : A p) : 0≤S p ∧ S p≤T p ∧ S p≤(H p).len := bounds (l p r).1 (ok p r).len
    have p1 (p) (r : A p) : Inside X (S p) :=
      ⟨(bnd p r).1,le_trans (bnd p r).2.1 (l p r).2⟩
    have p2 (p) (r : A p) : Inside X (T p-S p) := by
      have := bnd p r; have := (l p r).2
      constructor <;> grind
    have atCut (p) (r : A p) : Reg (T p-S p) (profile B (D p)) ∧
        I (profile B (rows (F p) m y t x (a₁ p) (k+1))) (T p)=
        I (weight B (H p)) (S p)+I (profile B (D p)) (T p-S p) :=
      slice (g:=profile B (D p)) hc (u p r) ((ok p r).regular B) (l p r).1 (ok p r).len
    have head := headScalar hc hx g d q' w bq ok sl p1 (fun p r => (bnd p r).2.2)
    have tail := ih (mul_pos xp i) b.next v f (s.sub sl) p2
      (fun p r J mem => z p r J (List.mem_cons.mpr (Or.inr mem))) (fun p r => (atCut p r).1)
    exact same (fun p r => (atCut p r).2) (head.add tail)
end Cells
end Optical

