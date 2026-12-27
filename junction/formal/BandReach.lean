import BandDouble
import BandPath
import VolJump
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {r y a b x Y : R} {C S : R → R → R} {p : Cr.Path R Y}

/-- Unit path, split at its midpoint, with both reflecting arms
eliminated in favor of their integrated responses. -/
def Reaches (r a b x : R) := (r=0 → x=1/2+a+(1/2)*b) ∧
  ∃ f g u v, Jump (fun _ => 1) (1/2) (1/2) r a b f g u v ∧ u (1/2)=1+r*x

def value (p : Cr.Path R Y) (y r a b : R) :=
  Coexist.mean (p.P.atR y r) (p.S.atR y r) (p.W.atR y r) a b r

theorem doubleHalf (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    (1:R)/2+1/2=1 := by
  have h : (2:R)*(1/2)=1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  grind

theorem valueZero (p : Cr.Path R Y) (y a b : R) : value p y 0 a b=1/2+a+(1/2)*b := by
  unfold value
  rw [Series.at_zero,Series.at_zero]
  simp only [Coexist.mean,Cr.Path.P,Cr.Path.S]
  grind

theorem bridgeAlgebra {A B P S W r a b : R}
    (c : 1+r*P=1+2*r*B*B) (s : S=2*A*B) (w : W=P+P) :
    1+r*P+r*a*S+r*b*(A+r*a*B)*B=1+r*Coexist.mean P S W a b r := by
  have h := doubleHalf R
  have z := congrArg (fun u => u*(r*a*b)) c
  dsimp only at z
  rw [s,w]
  unfold Coexist.mean
  grind

theorem reachesIff (hc : CompleteUnit R) (t : Transfer 1 (fun _ => 1) C S)
    (e : Fit C S p) (hr : 0 ≤ r) (y a b x : R) :
    Reaches r a b x ↔ x=value p y r a b := by
  have unit := doubleHalf R
  have hp : 0 < (1:R)/2 := by grind
  have hb := le_of_lt hp
  have v := t.restrict (show (1:R)/2 ≤ 1 by grind)
  obtain ⟨f,g,u,k,j,z⟩ := jumpExists t v hb hp unit hr a b
  obtain ⟨c,s⟩ := translated hc hr t hb unit
  rw [e.cos y r hr] at c z
  rw [e.sin y r hr] at s z
  have eq : u (1/2)=1+r*value p y r a b := by
    rw [z]
    exact bridgeAlgebra c s (Series.at_add p.P p.P y r)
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

#print axioms reachesIff
end Band
