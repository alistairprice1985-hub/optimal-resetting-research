import DiskLink
import CountGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {i j m : Nat} {u v' : Nat → R} {F G : Plane R} {C : R}

theorem arithmetic (ht : 0 < t) (h : 4*t ≤ Z) (ha : 64 ≤ A) (hp : 64*(p:R) ≤ A)
    (k1 : (k:R)*t ≤ Z+t) (n1 : (n:R)*t ≤ (2*(p:R)+2)*Z)
    (low : i ≤ p+28*m+8*k+(7*n+12*m)) (high : (j:R)*t ≤ 3*((p:R)+1)*Z) :
    ((i+j:Nat):R)*t ≤ A*(Z+t*(m:R)) := by
  have hz : 0 ≤ Z := by grind
  have ip : i ≤ p+40*m+8*k+7*n := by omega
  have e := natCast_le_natCast_of_le (R:=R) _ _ ip
  rw [Semiring.natCast_add,Semiring.natCast_add,Semiring.natCast_add,Semiring.natCast_mul,
    Semiring.natCast_mul,Semiring.natCast_mul,
    show ((40:Nat):R)=40 from Semiring.natCast_eq_ofNat 40,
    show ((8:Nat):R)=8 from Semiring.natCast_eq_ofNat 8,
    show ((7:Nat):R)=7 from Semiring.natCast_eq_ofNat 7] at e
  have := mul_le_mul_of_nonneg_right e (show 0 ≤ t by grind)
  have := mul_le_mul_of_nonneg_right (show 18*(p:R)+33 ≤ A by grind) hz
  have := mul_le_mul_of_nonneg_left (show t ≤ Z by grind) (Moments.cast_nn (R:=R) p)
  have := mul_le_mul_of_nonneg_right (show 40 ≤ A by grind)
    (mul_nonneg (show 0 ≤ t by grind) (Moments.cast_nn (R:=R) m))
  rw [Semiring.natCast_add]
  grind

theorem twoDisks (hc : CompleteUnit R) (ht : 0 < t) (h : 4*t ≤ Z)
    (ha : 64 ≤ A) (hp : 64*(p:R) ≤ A)
    (tan : Tangent F Z C) (cost : 2^14*C ≤ 2^p) (pole : PoleData G F Z t m p)
    (below : Count.Band u i 0 t) (inside : Interior G 0 (8*t) u i)
    (above : Count.Band v' j t Z) (outer : Interior F Z Z v' j) :
    ((i+j:Nat):R)*t ≤ A*(Z+t*(m:R)) := by
  have hz : 0 < Z := by grind
  obtain ⟨n,l,g⟩ := crossing hc p ht h
  obtain ⟨k,kz,v⟩ := stepCount hc ht hz
  have anchor := holeAnchor hc ht h (tilt_reg hz tan ht above outer)
    (centerPos hz tan) (edgePay hz tan cost) l
  have low := pole.small hc ht h tan below inside kz anchor
  have pp := Moments.cast_nn (R:=R) p
  have je := tangentJensen hc hz above ht tan outer cost (show (p:R) ≤ (p:R)+1 by grind)
  have hi := Count.high ht (by grind) above (by grind) je
  have op := Count.sum_mono (n:=j) (x:=fun _ => t) (y:=v') (fun i w => (above i w).1)
  rw [constSum] at op
  exact arithmetic ht h ha hp v g low (le_trans op hi)

/-- Both lists are in frequency coordinates after the square-root
    change of variable. The small list uses the pole-cleared function.
    The two lists partition the total selected multiplicity. -/
def GapData (n : Nat) (Z A D : R) :=
  64 ≤ A ∧ ∀ t, 0 < t → 4*t ≤ Z → ∃ (m p i j : Nat)
    (u v : Nat → R) (C : R) (F G : Plane R),
    n = i+j ∧ Count.Partition m (10*t) A D ∧ 64*(p:R) ≤ A ∧
    Tangent F Z C ∧ 2^14*C ≤ 2^p ∧ PoleData G F Z t m p ∧
    Count.Band u i 0 t ∧ Interior G 0 (8*t) u i ∧
    Count.Band v j t Z ∧ Interior F Z Z v j

theorem GapData.gap (hc : CompleteUnit R) (data : GapData n Z A D) : Count.Gap n Z A D := by
  intro t ht h
  obtain ⟨m,p,i,j,u,v,C,F,G,e,q,hp,ta,cost,pole,b,l,a,r⟩ := data.2 t ht h
  rw [e]
  exact ⟨m,twoDisks hc ht h data.1 hp ta cost pole b l a r,q⟩

#print axioms GapData.gap

end DiskProof
