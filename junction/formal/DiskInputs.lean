import DiskUpperQ
import DiskLowerQ
import DiskAnalytic
import DiskUpper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {m S : Nat → R → R} {F G : Plane R} {M : R} {i : Nat}

/-- A common squared-modulus profile on the tangent disk and its
    translated Cauchy charts. M is the positive reference mean. -/
structure Outer (F : Plane R) (m : Nat → R → R) (n : Nat) (K Z M : R) : Prop where
  series : Traced F (m 1) K Z Z n
  cont : ∀ x y, 0 < x → Cont F x y
  nn : ∀ x y, 0 < x → 0 ≤ F x y
  localMean : ∀ x y, 0 < x → rad Z x y ≤ Z^2 →
    ∃ r U V P Q, LocalMean F Z M x y r U V P Q

structure Inner (G F : Plane R) (m : Nat → R → R) (n i : Nat) (K Z M t : R) : Prop where
  series : Traced G (m 1) K 0 (8*t) n
  cont : ∀ x y, rad 0 x y = (8*t)^2 → Near x y (Cont G)
  charts : ∀ x y, rad 0 x y = (8*t)^2 → Clearing Z t M (G x y) i
  poles : ∀ x y, 16*rad t x y ≤ t^2 → Comparison F G x y t i

theorem Outer.tangent (hc : CompleteUnit R) (hz : 0 < Z) (pm : 0 < M)
    (o : Outer F m n K Z M) (anchor : 1 ≤ 4*F Z 0) :
    Tangent F Z (2^184) := localTangent hc hz pm o.cont o.nn anchor o.localMean

theorem Inner.poleData (hc : CompleteUnit R) (ht : 0 < t) (pm : 0 < M)
    (o : Inner G F m n i K Z M t) (anchor : 1 ≤ 4*F Z 0) :
    PoleData G F Z t i 200 :=
  ⟨fun x y h => (o.charts x y h).bound hc ht pm anchor,
    o.cont,fun x y h => (o.poles x y h).bound ht h⟩

theorem expCost (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
    [OrderedRing R] : (2:R)^14*2^184 ≤ 2^200 := by grind

def Gapped (F : Plane R) (m : Nat → R → R) (n : Nat) (K Z M A D : R) :=
  ∀ t, 0 < t → 4*t ≤ Z → ∃ i G, Count.Partition i (10*t) A D ∧ Inner G F m n i K Z M t

def Slow (m : Nat → R → R) (n : Nat) (K Z A D : R) :=
  ∃ (a h c L : R) (g : Nat → R → R),
    1 ≤ 1024*a ∧ a ≤ Z ∧ a^2 ≤ K*h ∧
    Count.SmallRates m g n h K c L ∧
    (NearData m K Z a (A^3*D) n ∨
      ∃ S, Moments.Ladder S n ∧ NearData (Count.weighted S m) K Z a (A^3*D) n)

theorem Slow.band (hc : CompleteUnit R) (hk : 0 < K)
    (ha : 12800 ≤ A) (d : Moments.Ladder m (n+1))
    (o : Outer F m n K Z M) (tan : Tangent F Z (2^184))
    (p : Slow m n K Z A D) : DiskProof.Data m n b K Z A D := by
  obtain ⟨a,h,c,L,g,v,z,r,t,w⟩ := p
  refine Or.inr ⟨a,h,c,L,g,v,z,r,t,?_⟩
  intro k l u x roots s q
  have der : Moments.Ladder m (k+1) := fun i hi => d i (by omega)
  have e := o.series.interior hc hk der roots s
    (fun i hi => by have := (q i hi).1; grind) l
  have cost : ((200:Nat):R) ≤ A^3 := by
    rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200]
    have := Moments.pow_le (show (0:R) < 12800 by grind) ha 3
    grind
  refine ⟨⟨F,_,200,tan,e,expCost R,cost⟩,?_⟩
  rcases w with v|⟨S,k1,g1⟩
  · exact Or.inl (v.witness hc hk der roots s q l)
  have sub : Moments.Ladder S k := fun i hi => k1 i (by omega)
  refine Or.inr ⟨S,sub,?_⟩
  intro j hj y t1 band scale h1
  have pre : Moments.Ladder (Count.weighted S m) (j+1) :=
    fun i hi => Count.weightedDer k1 d i (by omega)
  exact g1.witness hc hk pre h1 scale band (by omega)

#print axioms Slow.band

end DiskProof
