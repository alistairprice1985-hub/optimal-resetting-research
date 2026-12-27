import BandLoad
import BandArms
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {z : Params R} {m a b Y : R}
open Short.Vol
variable {x y : R} {f : R → R}

noncomputable def shortArm (z : Params R) (f : R → R) :=
  I f z.a+z.K*(I f z.L-I f z.a)
noncomputable def longArm (z : Params R) (y : R) (f : R → R) :=
  I f 1+(z.K-1)*(I f (y+z.t)-I f y)

theorem scaled (hc : CompleteUnit R) (p : BV 1 f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    (unitLaw hc).ok (fun t => f (a+b*t.val)) ∧
    b*(unitLaw hc).I (fun t => f (a+b*t.val))=I f (a+b)-I f a := by
  refine ⟨?_,change hc p ha hb h⟩
  obtain ⟨_,q⟩ := p
  exact ⟨_,pull q ha hb h⟩

theorem scale0 (hc : CompleteUnit R) (p : BV 1 f) (hb : 0 ≤ b) (h : b ≤ 1) :
    (unitLaw hc).ok (fun t => f (b*t.val)) ∧
    b*(unitLaw hc).I (fun t => f (b*t.val))=I f b := by
  have u := scaled hc p (le_refl _) hb (by grind)
  obtain ⟨_,q⟩ := p
  have z := (q.integral hc ⟨le_refl _,zero_le_one⟩).zero
  simpa only [show ∀ x : R, 0+x=x by intro; grind,z,show ∀ x : R, x-0=x by intro; grind] using u

theorem nearMass (hc : CompleteUnit R) (c : Cert z) (y : R) :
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

theorem farMass (hc : CompleteUnit R) (c : Cert z) (i : Coexist.Inside z.Y y) :
    Represents ((right c).mix (unitLaw hc)) (far z y) z.n (longArm z y) := by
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
  simp [far,put,if_pos i,Semiring.one_mul,longArm]
  rw [e.2,c.d,Semiring.mul_assoc,t.2]

#print axioms nearMass
#print axioms farMass
end Band
