import AsymArms
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Band Cr Short.Vol
variable {y r x : R}
noncomputable def longBand (z : Params R) (H y : R) (f : R → R) :=
  I f 1+(H-1)*(I f (y+z.t)-I f y)
noncomputable def longTail (z : Params R) (H y : R) (f : R → R) (x : R) :=
  tail f 1 x+(H-1)*(tail f (y+z.t) x-tail f y x)
theorem nearMass (hc : CompleteUnit R) (c : Witness w H z) (y : R) :
    Represents ((left c).mix (unitLaw hc)) (near z y) z.m (shortArm z) := by
  intro f h
  have := c.a
  have := c.L
  have := c.length
  obtain ⟨u,p⟩ := scale0 hc h (b:=z.a) (by grind) (by grind)
  obtain ⟨v,q⟩ := scaled hc h (a:=z.a) (b:=3*z.a) (by grind) (by grind) (by grind)
  rw [show z.a+3*z.a=z.L by grind] at q
  constructor
  · intro i
    cases i
    · exact u
    exact v
  rw [(left c).parts]
  simp [near,shortArm,mass,len]
  rw [p,Semiring.mul_assoc z.K,q]

theorem farMass (hc : CompleteUnit R) (c : Witness w H z) (i : Coexist.Inside z.Y y) :
    Represents ((right c).mix (unitLaw hc)) (far z y) z.n (longBand z H y) := by
  intro f h
  have l := i.2
  have := c.fits
  have t := scaled hc h i.1 (le_of_lt c.t) (show y+z.t ≤ 1 by grind)
  have e := scale0 hc h zero_le_one (le_refl _)
  simp only [Semiring.one_mul] at e
  constructor
  · intro j
    cases j
    · exact e.1
    change (unitLaw hc).ok (fun x => f (put z.Y y+z.t*x.val))
    unfold put
    rw [if_pos i]
    exact t.1
  rw [(right c).parts]
  simp [far,put,if_pos i,Semiring.one_mul,longBand]
  rw [e.2,c.d,Semiring.mul_assoc,t.2]

theorem nearRules (hc : CompleteUnit R) (c : Witness w H z) :
    Rules z.L (shortArm z) (nearTail z) := by
  have := c.a
  have := c.L
  have := c.length
  have u := plainRules hc (show Coexist.Inside 1 z.a from ⟨by grind,by grind⟩)
    (show z.a ≤ z.L by grind)
  have v := plainRules hc (show Coexist.Inside 1 z.L from ⟨by grind,by grind⟩) (le_refl _)
  exact combine z.K u v u

theorem farRules (hc : CompleteUnit R) (c : Witness w H z) (i : Coexist.Inside z.Y y) :
    Rules 1 (longBand z H y) (longTail z H y) := by
  obtain ⟨_,_⟩ := i
  have := c.t
  have := c.fits
  exact combine (H-1) (plainRules hc ⟨zero_le_one,le_refl _⟩ (le_refl _))
    (plainRules hc ⟨by grind,by grind⟩ (by grind))
    (plainRules hc ⟨by grind,by grind⟩ (by grind))

def Reaches (b c r u v x : R) := (r=0 → x=1/2+u+c*v) ∧
  ∃ f g i j, Jump (fun _ => 1) b c r u v f g i j ∧ i c=1+r*x

def Spatial (b c : R) (z : Params R) (H y r x : R) :=
  ∃ a d, Reflects z.L (shortArm z) (nearTail z) r a ∧
    Reflects 1 (longBand z H y) (longTail z H y) r d ∧ Reaches b c r a d x

#print axioms farMass

end Asym
