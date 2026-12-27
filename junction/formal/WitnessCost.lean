import WitnessFull
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {u v' : C R}

/-- A power of a local scalar majorant, optionally times a weight. -/
def Size (B : R) (n : Nat) (t : R) (z : C R) := mag z ≤ B^n*t

theorem Size.mk (h : mag u ≤ A) : Size A 1 1 u := by
  unfold Size
  grind

theorem Size.mul (a : Size B n x u) (b : Size B k y v') :
    Size B (n+k) (x*y) (u*v') := by
  have v := Count.product (magNN _) (magNN _) a b
  unfold Size
  rw [magMul,Semiring.pow_add]
  grind

theorem Size.weaken (a : Size B n x u) (p : 1≤B) (l : n≤k) (b : x≤y) (v : 0≤x) :
    Size B k y u := le_trans a
      (Count.product (High.pow_nn (show 0≤B by grind) n) v (High.pow_mono p l) b)

theorem Size.up (a : Size B n 1 u) (p : 2≤B) (l : n≤k) :
    Size B k 1 u := a.weaken (by grind) l (le_refl _) zero_le_one

theorem Size.times (a : Size B n 1 u) (b : Size B k 1 v') :
    Size B (n+k) 1 (u*v') := by
  have := a.mul b
  rw [Semiring.one_mul] at this
  exact this

theorem Size.sum (p : 2≤B) (a : Size B n 1 u) (b : Size B n 1 v') :
    Size B (n+1) 1 (u+v') := by
  have := magAdd u v'
  have := mul_le_mul_of_nonneg_left p (High.pow_nn (show 0≤B by grind) n)
  unfold Size at *
  rw [Semiring.pow_succ]
  grind

theorem Size.two (p : 2≤B) : Size B 1 1 (real 2) :=
  Size.mk (by rw [magReal (by grind)]; exact p)

structure J2 (R : Type) where
  value : C R
  first : C R
  second : C R

def plus (x y : J2 R) : J2 R :=
  ⟨x.value+y.value,x.first+y.first,x.second+y.second⟩
def times (x y : J2 R) : J2 R :=
  ⟨x.value*y.value,x.first*y.value+x.value*y.first,
    x.second*y.value+real 2*x.first*y.first+x.value*y.second⟩
def clock (z : C R) : J2 R := ⟨z,real 1,real 0⟩
def responseJet (z : C R) (V W x : J2 R) := plus V (times W (times (clock z) x))
def derivative (z : C R) (P S V W x y : J2 R) :=
  (plus (plus P (times S x)) (times (responseJet z V W x) y)).first
def correction (z : C R) (S V W x y : J2 R) :=
  let Y := times (responseJet z V W x) y
  S.value*Y.second+real 2*S.first*Y.first

structure Bounded (B : R) (n : Nat) (x : J2 R) : Prop where
  val : Size B n 1 x.value
  fst : Size B n 1 x.first
  snd : Size B n 1 x.second

variable {j₁ j₂ : J2 R}
theorem Bounded.up (h : Bounded B n j₁) (p : 2≤B) (l : n≤k) : Bounded B k j₁ :=
  ⟨h.val.up p l,h.fst.up p l,h.snd.up p l⟩

theorem Bounded.add (h : Bounded B n j₁) (u : Bounded B n j₂) (p : 2≤B) :
    Bounded B (n+1) (plus j₁ j₂) :=
  ⟨Size.sum p h.val u.val,Size.sum p h.fst u.fst,Size.sum p h.snd u.snd⟩

theorem Bounded.mul (h : Bounded B n j₁) (u : Bounded B k j₂) (p : 2≤B) :
    Bounded B (n+k+3) (times j₁ j₂) := by
  refine ⟨(h.val.times u.val).up p (by omega),
    (Size.sum p (h.fst.times u.val) (h.val.times u.fst)).up p (by omega),?_⟩
  have t : Size B (n+k+1) 1 (real 2*j₁.first*j₂.first) :=
    (((Size.two p).times h.fst).times u.fst).up p (by omega)
  exact Size.sum p (Size.sum p ((h.snd.times u.val).up p (by omega)) t)
    ((h.val.times u.snd).up p (by omega))

#print axioms Bounded.mul

end Witness
