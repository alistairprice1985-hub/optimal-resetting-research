import HorizonMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

variable [Euclidean R] {m₀ : Nat → R → R} {G : Plane R}
/-- Keep the low-frequency and large-band estimates separate, before
    the coarse fourth-power comparison of Bridge.Long.bound. -/
theorem splitData (l:Bridge.Long m₀ n K Z A D) (hc:CompleteUnit R)
    (hk:1≤K) (ha:12800≤A) (d:Ladder m₀ (n+1))
    (o:Outer G m₀ n K Z M) (tan:Tangent G Z (2^184)) (b:R) :
    ∃a h c L:R,∃g:Table R,0<a ∧ a≤Z ∧ 1≤A^2*a ∧ a^2≤K*h ∧
      Count.SmallRates m₀ g n h K c L ∧ Count.LargeRates m₀ n b K a Z (A^2) D:=by
  obtain ⟨a,h,c,L,g,f,c',w,z,s,v,p,r⟩ := l.data
  have pa := v.scale.1
  have az := v.scale.2.1
  have cost : ((200:Nat):R) ≤ A^2 := by
    rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200]
    have := Moments.pow_le (show (0:R) < 12800 by grind) ha 2
    grind
  have band : BandData m₀ n b K a Z (A^2) D := by
    intro k l u x roots t q
    have der : Moments.Ladder m₀ (k+1) := fun i hi => d i (by omega)
    have e := o.series.interior hc (by grind) der roots t
      (fun i hi => lt_of_lt_of_le pa (q i hi).1) l
    refine ⟨⟨G,_,200,tan,e,expCost R,cost⟩,?_⟩
    rcases r with b|⟨S,k1,h1,r⟩
    · have data := v.interior (m:=m₀) hc (show 0 < K by grind) (square p)
        (fun x px => Bridge.direct (b x px))
      exact Or.inl (data.witness hc (by grind) der roots t q l)
    have sub : Moments.Ladder S k := fun i hi => k1 i (by omega)
    refine Or.inr ⟨S,sub,?_⟩
    intro j hj y t1 b1 s1 v1
    have pre : Moments.Ladder (Count.weighted S m₀) (j+1) :=
      fun i hi => Count.weightedDer k1 d i (by omega)
    have data := v.interior (m:=Count.weighted S m₀) hc (show 0 < K by grind) (square p)
      (fun x px => Bridge.auxiliary (h1 x px) (r x px))
    exact data.witness hc (by grind) pre v1 s1 b1 (by omega)
  exact ⟨a,h,c,L,g,pa,az,w,z,s.small hk,band.large hc pa az⟩
#print axioms splitData

end Prism.Precision
