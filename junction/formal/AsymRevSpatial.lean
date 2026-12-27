import AsymRevCoexist
import AsymRevRoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Band Short.Vol
variable {C S : R → R → R} {Y y r x : R} {p : Road w Y}

def Spatial (b c : R) (z : Params R) (H y r x : R) :=
  ∃ a d, Reflects z.L (shortArm z) (nearTail z) r a ∧
    Reflects 1 (longBand z H y) (longTail z H y) r d ∧ Asym.Reaches b c r d a x

theorem spatialIff (hc : CompleteUnit R) (c : Witness w H z) (i : Coexist.Inside z.Y y)
    (hr : 0 ≤ r) (t : Transfer 1 (fun _ => 1) C S) {a : Road w z.Y} (e : Match C S a) :
    Spatial w.b w.c z H y r x ↔
    x=value a y r (z.n*(other hc c).law.I ((other hc c).val ((other hc c).f y r)))
      (z.m*(primary hc c).law.I ((primary hc c).val ((primary hc c).f y r))) := by
  simp only [Spatial,reflectsIff hc (nearRules hc c),reflectsIff hc (farRules hc c i)]
  have ua (a : R) := loadIff (x:=a) hc c.m (firstPlan hc c) i hr (nearMass hc c y)
  have vb (b : R) := loadIff (x:=b) hc c.npos (otherPlan hc c) i hr (farMass hc c i)
  constructor
  · rintro ⟨a,b,j,k,h⟩
    have l := (ua a).mp j
    have m := (vb b).mp k
    subst a b
    exact (Asym.reachesIff hc t e hr y _ _ x).mp h
  intro h
  exact ⟨_,_,(ua _).mpr rfl,(vb _).mpr rfl,(Asym.reachesIff hc t e hr y _ _ x).mpr h⟩

theorem spatial (hc : CompleteUnit R) (c : Witness w H z) (f : Test w z)
    (t : Transfer 1 (fun _ => 1) C S) {a : Road w z.Y} (e : Match C S a)
    (g : ∀ y r, 0 ≤ r → w.c+r*(w.c*w.J) ≤ a.T.atR y r) :
    ∃ M : R → R → R, Coexistence z.Y M ∧
      ∀ y, Coexist.Inside z.Y y → ∀ r, 0 ≤ r → ∀ x, Spatial w.b w.c z H y r x ↔ x=M y r := by
  obtain ⟨s⟩ := short hc c
  let d := build c s (long hc c) a
  refine ⟨_,coexist d c f g hc,?_⟩
  intro y i r j x
  rw [spatialIff hc c i j t e,equation,←(primary hc c).value i j,←(other hc c).value i j]
  rfl

def Tie (b c H L : R) : Prop :=
  ∃ z : Params R, z.L=L ∧ 0<z.a ∧ z.L=4*z.a ∧ z.L<1 ∧
    1<z.K ∧ z.K≤H ∧ (9*H*L^2<4 → 9*H*L^2<4*(3*b^2+c^2) → z.K=H) ∧
    ∃ y, 0<y ∧ 0<z.t ∧ y+z.t<1 ∧ ∃ M : R → R,
      (∀ r, 0 ≤ r → ∀ u, Spatial b c z H y r u ↔ u=M r) ∧
      (∃ d, 0<d ∧ RightSlope M d) ∧
      (∀ r, 0 ≤ r → M 0 ≤ M r) ∧ ∃ r, 0<r ∧ M r=M 0

theorem tie (hc : CompleteUnit R) (e : Witness w H z) (f : Test w z)
    (t : Transfer 1 (fun _ => 1) C S) {a : Road w Y} (k : Match C S a)
    (g : ∀ y r, 0 ≤ r → w.c+r*(w.c*w.J) ≤ a.T.atR y r)
    (y0 : z.Y=Y) {L : R} (u : z.L=L) (v : z.K≤H)
    (eq : 9*H*L^2<4 → 9*H*L^2<4*(3*w.b^2+w.c^2) → z.K=H) :
    Tie w.b w.c H L := by
  subst Y
  obtain ⟨M,⟨y,l,r,p,h,j⟩,q⟩ := spatial hc e f t k g
  have := e.fits
  exact ⟨z,u,e.a,e.L,e.length,e.K,v,eq,y,l,e.t,by grind,M y,
    q y ⟨le_of_lt l,le_of_lt r⟩,p,h,j⟩
#print axioms tie
end Asym.Rev
