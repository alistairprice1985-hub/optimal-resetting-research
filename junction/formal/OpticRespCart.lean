import OpticVary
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
theorem Cart.gainCont (h : Cart n A f) (z : ∀ X,A X → mag (f X)<1) :
    Cart n A (fun X => gain (f X)) := by
  apply ((Cart.const (real 1)).sub h).quot ((Cart.const (real 1)).add h)
  intro X t
  have i := floorAdd (real 1) (f X)
  rw [magReal zero_le_one] at i
  have := z X t;grind
def response (p : Nat → R) (m : Nat) (d y : R) (k : Nat) (z W V : C R) :=
  let f := grid p m
  let q := load z (finishLoad p m d y k V)
  real (amp p d)*(z*gain (f.path k W q)-real (reference f m y))
theorem responseCart (h : ∀ i,Scalar n A (fun X => P X i))
    (p : ∀ X,A X → Plan (P X) m d y)
    (i : 0≤y) (j : y≤1) (l : mag W≤1) (u : 0<z.re) (v : Cart n A f)
    (q : ∀ X,A X → 0≤dot z (f X)) (k : Nat) :
    Cart n A (fun X => response (P X) m d y k z W (f X)) := by
  let F := fun X => grid (P X) m
  have B : Bank n A m F := Bank.seed h p
  have D : Scalar n A (fun X => (density (P X) m d y k)⁻¹) :=
    (B.finish i j (B.firstScalar i j (h 0) d) k).inv (fun X t => by
      have a := ((p X t).endCap k).1;unfold density at a;grind)
  have b0 : mag (real y)≤1 := by rw [magReal i];exact j
  have ref (G : (Nat → R) → Stage R) (r : Bank n A m G) :
      Scalar n A (fun X => reference (G X) m y) :=
    ((r.reflect b0).gainCont (fun X t => by have := (r.good X t).tinyR b0;grind)).re
  let T := fun X => finishLoad (P X) m d y k (f X)
  have T0 : Cart n A T := (Cart.scalar (ref _ (B.exit k))).add ((Cart.scalar D).mul v)
  have pass (X) (t : A X) : 0<dot z (T X) := (p X t).passive u (q X t) k
  have t0 : Cart n A (fun X => load z (T X)) :=
    ((Cart.const z).sub T0).quot ((Cart.const z).add T0)
      (fun X t => lt_of_le_of_lt (magNN _) (loadGap (pass X t)))
  have t1 := B.path l t0 (fun X t => le_of_lt (loadDisk (pass X t))) k
  have t2 := t1.gainCont (fun X t => (B.good X t).interior l k (loadDisk (pass X t)))
  have a := (Scalar.const d).mul ((Scalar.const 1).add (h 0))
  exact (Cart.scalar a).mul (((Cart.const z).mul t2).sub (Cart.scalar (ref _ B)))
#print axioms responseCart
end Optical
