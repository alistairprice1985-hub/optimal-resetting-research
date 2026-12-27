import BandWeights
import BandReach
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {z : Params R} {r y x : R} {C S : R → R → R} {p : Cr.Path R z.Y}

/-- Physical Green equations on both reflecting arms and the spatial
transmission equation on the unit path split at its midpoint. -/
def Physical (z : Params R) (y r x : R) :=
  ∃ a b, Load (shortArm z) r a ∧ Load (longArm z y) r b ∧ Reaches r a b x

theorem physicalIff (hc : CompleteUnit R) (c : Cert z) (i : Coexist.Inside z.Y y)
    (hr : 0 ≤ r) (t : Transfer 1 (fun _ => 1) C S) (e : Fit C S p) :
    Physical z y r x ↔ x=Cr.objective (z:=z) (primary hc c) (other hc c) p y r := by
  have ua (a : R) := loadIff (x:=a) hc c.m (firstPlan hc c) i hr (nearMass hc c y)
  have vb (b : R) := loadIff (x:=b) hc c.npos (otherPlan hc c) i hr (farMass hc c i)
  constructor
  · rintro ⟨a,b,j,k,h⟩
    have l := (ua a).mp j
    have m := (vb b).mp k
    subst a b
    exact (reachesIff hc t e hr y _ _ x).mp h
  intro h
  exact ⟨_,_,(ua _).mpr rfl,(vb _).mpr rfl,(reachesIff hc t e hr y _ _ x).mpr h⟩

theorem physical (hc : CompleteUnit R) (c : Cert z) :
    ∃ M : R → R → R, Coexistence z.Y M ∧
      ∀ y, Coexist.Inside z.Y y → ∀ r, 0 ≤ r → ∀ x, Physical z y r x ↔ x=M y r := by
  obtain ⟨C,S,t,k⟩ := pairExists hc zero_lt_one (speed R)
  obtain ⟨p,e⟩ := path hc z.Y k
  exact ⟨_,coexistence hc c p,fun _ i _ hr _ => physicalIff hc c i hr t e⟩

theorem sample (hc : CompleteUnit R) :
    let z := Sample.data R
    (2:R)/9 < z.K*z.L^2 ∧ z.K*z.L^2 < (2:R)/9+1/1000000000000 ∧
    ∃ y : R, 0 < y ∧ y < z.Y ∧ ∃ M : R → R,
      (∀ r, 0 ≤ r → ∀ x, Physical z y r x ↔ x=M r) ∧
      (∃ d, 0 < d ∧ RightSlope M d) ∧ (∀ r, 0 ≤ r → M 0 ≤ M r) ∧
      ∃ r, 0 < r ∧ M r=M 0 := by
  obtain ⟨c,i,j,_⟩ := threshold_witness hc
  obtain ⟨M,⟨y,l,u,h,k,t⟩,q⟩ := physical hc c
  exact ⟨i,j,y,l,u,M y,q y ⟨le_of_lt l,le_of_lt u⟩,h,k,t⟩

#print axioms physicalIff
#print axioms physical
#print axioms sample
end Band
