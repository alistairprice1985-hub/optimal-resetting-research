import WitnessSecond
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

variable [Euclidean R] {f : Map R} {m : Table R} {b₀ : R}

def order (h p : Nat) := h+2*p+12

theorem countCost {h : Nat} (ha : 12800≤A) (hd : 1≤D) (ep : (p:R)≤A)
    (ek : (k:R)≤A) (eh : (h:R)≤A*D) :
    ((p+12*order h p+5*k:Nat):R) ≤ A^2*D := by
  have g := mul_le_mul_of_nonneg_left hd (show 0≤A by grind)
  have t := mul_le_mul_of_nonneg_right ha (show 0≤A*D by grind)
  unfold order
  simp only [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 12,
    Semiring.natCast_eq_ofNat 2,Semiring.natCast_eq_ofNat 5]
  grind

theorem orderFactor (h p : Nat) :
    (2:R)^(order h p)=4096*2^h*2^p*2^p := by
  unfold order
  rw [show 2*p=p+p by omega,Semiring.pow_add,Semiring.pow_add,Semiring.pow_add]
  grind

theorem orderSide {h : Nat} (l : X ≤ 2^h) (u : B ≤ 2^p) (g : 1+Y ≤ 2^p)
    (x : 0<X) (b : 0<B) (y : 0≤Y) (s1 : s≤1) :
    2048*s*X*B*(1+Y) < 2^order h p := by
  have t := Count.product (le_of_lt x) (le_of_lt b) l u
  have v := Count.product (le_of_lt (mul_pos x b)) (show 0≤1+Y by grind) t g
  have q := mul_pos (mul_pos x b) (show 0 < 1+Y by grind)
  have e := mul_le_mul_of_nonneg_right s1 (le_of_lt q)
  rw [orderFactor]
  grind

theorem orderFirst {h : Nat} (l : X ≤ 2^h) (x : 0<X) (p : Nat) :
    8*X < 2^order h p := by
  have v := orderSide (s:=1) l (B:=1) (Y:=0) (p:=p)
    (by have := High.pow_mono (show (1:R) ≤ 2 by grind) (show 0≤p by omega)
        rw [Semiring.pow_zero] at this; exact this)
    (by have := High.pow_mono (show (1:R) ≤ 2 by grind) (show 0≤p by omega)
        rw [Semiring.pow_zero] at this; grind)
    x zero_lt_one (le_refl _) (le_refl _)
  grind

/-- Power envelope and analytic data without the lower witness.
    p is a dyadic allowance for fixed constants. -/
structure Envelope (f : Map R) (Z a A E L : R) (n N k p : Nat) : Prop where
  scale : 0<a ∧ a≤Z ∧ a≤1
  positive : 0<L ∧ 0<E
  cost : L^2≤2^p*E^2 ∧ (p:R)≤A ∧ (k:R)≤A
  smooth : ∀ z, Slit z → Germ (n+3) f z
  center : Germ (N+3) f (real (a^2))
  bound : ∀ z : C R, a≤4*z.re → mag z≤2*Z → mag (f (z*z)) ≤ L*(1+mag z)^k

theorem Envelope.detection {h : Nat} (e : Envelope f Z a A E L n (order h p) k p)
    (ha : 12800≤A) (hd : 1≤D) (eh : (h:R)≤A*D)
    (w : Anchor f (a^2) L (p+12*order h p)) :
    Detection f Z a (A^2*D) n :=
  ⟨e.scale,e.smooth,L,k,_,e.positive.1,
    countCost ha hd e.cost.2.1 e.cost.2.2 eh,e.bound,w⟩

#print axioms Envelope.detection

end Witness
