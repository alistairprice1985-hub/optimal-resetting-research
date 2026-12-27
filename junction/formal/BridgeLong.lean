import BridgeSurvival
import BridgeFlexible
import BridgeDetection
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {m : Nat → R → R} {u : Nat → R}
variable {F : Plane R} {M : R}

structure Long (m : Nat → R → R) (n : Nat) (K Z A D : R) : Prop where
  data : ∃ (a h c L : R) (g : Nat → R → R) (f : Map R) (alpha : R),
    1 ≤ A^2*a ∧ a^2 ≤ K*h ∧ PhysicalLow m g n h K c L ∧
    Detection f Z a (A^2*D) n ∧ 0 < alpha ∧
    ((∀ x, 0<x → real alpha*f (real (K*x))=real (-(m 1 x))) ∨
      ∃ S, Moments.Ladder S n ∧ (∀ x, 0<x → 1 ≤ S 0 x) ∧
        ∀ x, 0<x → real alpha*f (real (K*x))=real (2*S 0 x*m 2 x+2*S 1 x*m 1 x))

theorem Long.bound (l : Long m n K Z A D) (hc : CompleteUnit R)
    (hk : 1 ≤ K) (ha : 12800 ≤ A) (hd : 1 ≤ D) (endp : K*b ≤ Z^2)
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (o : Outer F m n K Z M) (tan : Tangent F Z (2^184)) (scale : Z^2 ≤ 384*K) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  obtain ⟨a,h,c,L,g,f,c',w,z,s,v,p,r⟩ := l.data
  have pa := v.scale.1
  have az := v.scale.2.1
  have cost : ((200:Nat):R) ≤ A^2 := by
    rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200]
    have := Moments.pow_le (show (0:R) < 12800 by grind) ha 2
    grind
  have band : BandData m n b K a Z (A^2) D := by
    intro k l u x roots t q
    have der : Moments.Ladder m (k+1) := fun i hi => d i (by omega)
    have e := o.series.interior hc (by grind) der roots t
      (fun i hi => lt_of_lt_of_le pa (q i hi).1) l
    refine ⟨⟨F,_,200,tan,e,expCost R,cost⟩,?_⟩
    rcases r with b|⟨S,k1,h1,r⟩
    · have data := v.interior (m:=m) hc (show 0 < K by grind) (square p)
        (fun x px => direct (b x px))
      exact Or.inl (data.witness hc (by grind) der roots t q l)
    have sub : Moments.Ladder S k := fun i hi => k1 i (by omega)
    refine Or.inr ⟨S,sub,?_⟩
    intro j hj y t1 b1 s1 v1
    have pre : Moments.Ladder (Count.weighted S m) (j+1) :=
      fun i hi => Count.weightedDer k1 d i (by omega)
    have data := v.interior (m:=Count.weighted S m) hc (show 0 < K by grind) (square p)
      (fun x px => auxiliary (h1 x px) (r x px))
    exact data.witness hc (by grind) pre v1 s1 b1 (by omega)
  have a2 : 1 ≤ A^2 := by have := Count.one (show 1 ≤ A by grind) (show 1 ≤ A by grind); grind
  obtain ⟨i,j,eq,r1,r2⟩ := splitFlex hc hk pa w az a2 hd endp z d (s.small hk)
    (band.large hc pa az) roots
  rw [eq]
  exact Count.combine hk (by grind) hd scale r1 r2

#print axioms Long.bound

end Bridge
