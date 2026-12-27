import BridgeRoot
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {u : C R} {L : R}

theorem diskRegion (d : Count.Disk Z a w v r) (h : rad Z x y ≤ r^2) :
    0 < x ∧ a ≤ 4*x ∧ mag (C.mk x y) ≤ 2*Z := by
  have p := d.pos
  have e := d.radius
  have q := d.size
  have m := rect (show 0 < r by grind) h
  refine ⟨by grind,by grind,?_⟩
  apply sq_le (by grind)
  rw [magRad]
  have s := mul_le_mul_of_nonneg_left (show x≤2*Z by grind) (show 0≤Z by grind)
  have z := Count.product (show 0≤r by grind) (show 0≤r by grind)
    (show r≤Z by grind) (show r≤Z by grind)
  unfold rad at *
  grind

theorem edgeEnvelope (px : 0 < x) (_s : 0 < L)
    (e : mag u ≤ L*(1+mag (C.mk x y))^k) :
    sqn u ≤ L^2*2^k*(rad (-1) x y)^k := by
  have h : (1+mag (C.mk x y))^2 ≤ 2*rad (-1) x y := by
    have := sq_nonneg (a:=1-mag (C.mk x y))
    have := magSq (C.mk x y)
    unfold rad
    dsimp only at *
    grind
  have a := powWeak sq_nonneg h k
  rw [Moments.pow_mul_base] at a
  have b := mul_le_mul_of_nonneg_left a (sq_nonneg (a:=L))
  have q := powWeak (magNN _) e 2
  rw [magSq,Moments.pow_mul_base,Moments.pow_mul_exp,Nat.mul_comm k 2,
    ←Moments.pow_mul_exp] at q
  rw [Semiring.mul_assoc]
  exact le_trans q b

theorem pointEnvelope (d : Count.Disk Z a w v r) (small : a ≤ 1)
    (l : L^2 ≤ 2^p*sqn u) (k : Nat) :
    L^2*2^k*(rad (-1) w v)^k ≤ 2^(p+5*k)*sqn u := by
  have h : 2*rad (-1) w v ≤ 2^5 := by
    obtain ⟨s,t,b⟩ := d.box
    have pa := d.pos
    have v1 := Count.product (le_of_lt pa) (le_of_lt pa) small small
    have w1 := Count.product (show 0≤4*w by grind) (show 0≤4*w by grind)
      (show 4*w≤5 by grind) (show 4*w≤5 by grind)
    unfold rad
    grind
  have q : 0 ≤ 2*rad (-1) w v := by
    have := sq_nonneg (a:=w-(-1))
    have := sq_nonneg (a:=v)
    unfold rad
    grind
  have m := Count.product (sq_nonneg (a:=L)) (High.pow_nn q k) l (powWeak q h k)
  rw [Moments.pow_mul_base,Moments.pow_mul_exp] at m
  rw [Semiring.pow_add]
  grind

#print axioms pointEnvelope

end Bridge
