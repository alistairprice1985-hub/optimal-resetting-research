import AsymModel
import AsymWeights
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Band Short.Vol
variable {C S : R → R → R} {Y y r x : R} {p : Road w Y}
def value (a : Road w Y) (y r u v : R) :=
  mean (a.base.P.atR y r) (a.base.S.atR y r) (a.T.atR y r) (a.W.atR y r) u v r

theorem valueZero (p : Road w Y) (y a b : R) : value p y 0 a b=1/2+a+w.c*b := by
  unfold value
  rw [Series.at_zero,Series.at_zero,Series.at_zero,(p.t0 y).1]
  simp only [mean,Cr.Path.P,Cr.Path.S]
  grind

theorem reachesIff (hc : CompleteUnit R) (t : Transfer 1 (fun _ => 1) C S)
    (e : Match C S p) (hr : 0 ≤ r) (y a b x : R) :
    Reaches w.b w.c r a b x ↔ x=value p y r a b := by
  have hb := le_of_lt w.hb
  have hp := w.hc
  have unit := w.unit
  have v := t.restrict (show w.c ≤ 1 by grind)
  obtain ⟨f,g,u,k,j,z⟩ := jumpExists t v hb hp unit hr a b
  rw [e.cos y r hr,e.sin y r hr] at z
  have eq : u w.c=1+r*value p y r a b := by
    rw [z,value,←e.branch y r hr,←e.cross y r hr,mean]
    grind
  constructor
  · rintro ⟨origin,F,G,U,V,q,target⟩
    by_cases l : r=0
    · subst r; rw [origin rfl,valueZero]
    have h := q.unique hc t v hb hp unit hr j
    rw [target,eq] at h
    have rp : 0 < r := by grind
    exact le_antisymm (YLow.cancel rp (by grind)) (YLow.cancel rp (by grind))
  intro l
  subst x
  exact ⟨fun h => by rw [h,valueZero],_,_,_,_,j,eq⟩

theorem spatialIff (hc : CompleteUnit R) (c : Witness w H z) (i : Coexist.Inside z.Y y)
    (hr : 0 ≤ r) (t : Transfer 1 (fun _ => 1) C S) {a : Road w z.Y} (e : Match C S a) :
    Spatial w.b w.c z H y r x ↔ x=objective (z:=z) (primary hc c) (other hc c) a y r := by
  simp only [Spatial,reflectsIff hc (nearRules hc c),reflectsIff hc (farRules hc c i)]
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

theorem spatial (hc : CompleteUnit R) (c : Witness w H z)
    (t : Transfer 1 (fun _ => 1) C S) {a : Road w z.Y} (e : Match C S a) :
    ∃ M : R → R → R, Coexistence z.Y M ∧
      ∀ y, Coexist.Inside z.Y y → ∀ r, 0 ≤ r → ∀ x, Spatial w.b w.c z H y r x ↔ x=M y r := by
  obtain ⟨s⟩ := short hc c
  exact ⟨_,transfer hc c s (long hc c) a,fun _ i _ hr _ => spatialIff hc c i hr t e⟩
#print axioms spatial
end Asym
