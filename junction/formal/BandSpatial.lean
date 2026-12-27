import BandFlux
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {a b x y L K : R} {f g : R → R}
variable {z : Params R} {y r x : R}

noncomputable def nearTail (z : Params R) (f : R → R) (x : R) :=
  tail f z.a x+z.K*(tail f z.L x-tail f z.a x)
noncomputable def farTail (z : Params R) (y : R) (f : R → R) (x : R) :=
  tail f 1 x+(z.K-1)*(tail f (y+z.t) x-tail f y x)

theorem nearRules (hc : CompleteUnit R) (c : Cert z) :
    Rules z.L (shortArm z) (nearTail z) := by
  have := c.a
  have := c.L
  have := c.length
  have u := plainRules hc (show Coexist.Inside 1 z.a from ⟨by grind,by grind⟩)
    (show z.a ≤ z.L by grind)
  have v := plainRules hc (show Coexist.Inside 1 z.L from ⟨by grind,by grind⟩) (le_refl _)
  exact combine z.K u v u

theorem farRules (hc : CompleteUnit R) (c : Cert z) (i : Coexist.Inside z.Y y) :
    Rules 1 (longArm z y) (farTail z y) := by
  obtain ⟨_,_⟩ := i
  have := c.t
  have := c.fits
  exact combine (z.K-1) (plainRules hc ⟨zero_le_one,le_refl _⟩ (le_refl _))
    (plainRules hc ⟨by grind,by grind⟩ (by grind))
    (plainRules hc ⟨by grind,by grind⟩ (by grind))

def Spatial (z : Params R) (y r x : R) :=
  ∃ a b, Reflects z.L (shortArm z) (nearTail z) r a ∧
    Reflects 1 (longArm z y) (farTail z y) r b ∧ Reaches r a b x

theorem spatialIff (hc : CompleteUnit R) (c : Cert z) (i : Coexist.Inside z.Y y) :
    Spatial z y r x ↔ Physical z y r x := by
  simp only [Spatial,Physical,reflectsIff hc (nearRules hc c),reflectsIff hc (farRules hc c i)]

theorem spatial (hc : CompleteUnit R) (c : Cert z) :
    ∃ M : R → R → R, Coexistence z.Y M ∧
      ∀ y, Coexist.Inside z.Y y → ∀ r, 0 ≤ r → ∀ x, Spatial z y r x ↔ x=M y r := by
  obtain ⟨M,h,u⟩ := physical hc c
  exact ⟨M,h,fun y i r hr x => (spatialIff hc c i).trans (u y i r hr x)⟩

theorem nearThreshold (hc : CompleteUnit R) :
    let z := Sample.data R
    1 < z.K ∧ 0 < z.a ∧ z.L=4*z.a ∧ z.L < 1 ∧
    (2:R)/9 < z.K*z.L^2 ∧ z.K*z.L^2 < (2:R)/9+1/1000000000000 ∧
    ∃ y : R, 0 < y ∧ 0 < z.t ∧ y+z.t < 1 ∧ ∃ M : R → R,
      (∀ r, 0 ≤ r → ∀ x, Spatial z y r x ↔ x=M r) ∧
      (∃ d, 0 < d ∧ RightSlope M d) ∧ (∀ r, 0 ≤ r → M 0 ≤ M r) ∧
      ∃ r, 0 < r ∧ M r=M 0 := by
  obtain ⟨c,i,j,_⟩ := threshold_witness hc
  obtain ⟨M,⟨y,l,u,h,k,t⟩,q⟩ := spatial hc c
  have v := c.fits
  exact ⟨c.K,c.a,c.L,c.length,i,j,y,l,c.t,by grind,M y,q y ⟨le_of_lt l,le_of_lt u⟩,h,k,t⟩

#print axioms spatial
#print axioms nearThreshold
end Band
