import AngleAdaptive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
open Short.Phys
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {d : Segment w₁ L₁ K₁} {e : Segment w₂ L₂ K₂}
variable {C S A B : R → R → R} {P T V W : R → Jet R}
variable {X Y : R → Jet R}
def centerProfile (P T X Y : R → Jet R) :=
  fun r => YLow.add (YLow.add (P r) (times (T r) (X r))) (times (T r) (Y r))

theorem centerCriterion (hc : CompleteUnit R) (p : PathMean P) (t : PathFactor T)
    (pos : ∀ r, 0 ≤ r → 0 < (T r).v) (x : Response X) (y : Response Y) :
    Curve (centerProfile P T X Y) ∧ Unimodal (centerProfile P T X Y) := by
  let M := centerProfile P T X Y
  have d : Curve M := (p.toCurve.add (t.toCurve.mul x.toCurve)).add (t.toCurve.mul y.toCurve)
  have good (r : R) (hr : 0 ≤ r) : 0 < twist (T r) (M r) := by
    have h := shapeAll hc t.toCurve t.atZero t.signs hr
    have := twistSquare h (x.tail r hr)
    have := twistSquare h (y.tail r hr)
    have u : 0 < twist (T r) (P r) := by
      have := mul_pos (pos r hr) (p.pos r hr).2
      have := mul_nonneg h.inc (p.pos r hr).1
      unfold twist
      grind
    unfold M centerProfile
    rw [twistAdd,twistAdd]
    grind
  have up (a b : R) (ha : 0 ≤ a) (ab : a < b) : sq T a*grad M a < sq T b*grad M b := by
    apply (gain t.toCurve d).strict hc ha ab
    intro r i _
    have hr := le_trans ha (le_of_lt i)
    exact mul_pos (pos r hr) (good r hr)
  have high (r : R) (hr : 0 ≤ r) : r ≤ 24*val M r := by
    have := p.growing r hr
    have := mul_nonneg (le_of_lt (pos r hr)) (x.tail r hr).nn
    have := mul_nonneg (le_of_lt (pos r hr)) (y.tail r hr).nn
    simp only [val,M,centerProfile,YLow.add,times]
    grind
  have pos2 (r : R) (hr : 0 ≤ r) : 0 ≤ sq T r := le_of_lt (mul_pos (pos r hr) (pos r hr))
  exact ⟨d,unique d.diff hc high pos2 up,fun a b => oneZero (a:=a) (b:=b) up,
    fun a l => positiveAtZeroDerivative (pos a l) (good a l)⟩

/-- At the junction the length restriction disappears. -/
theorem center (hc : CompleteUnit R) (speed : Speed 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂) :
    ∃ M : R → Jet R, Curve M ∧ Unimodal M ∧
      ∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ 0 1 L₁ L₂ r x ↔ x=(M r).v := by
  obtain ⟨C,S,a⟩ := transferExists hc zero_le_one speed
  obtain ⟨p⟩ := solverExists d
  obtain ⟨q⟩ := solverExists e
  have unit : (0:R)+1=1 := by grind
  have i : Transfer 1 (fun x => w (0+x)) C S := by
    rw [show (fun x => w (0+x))=w by funext x; rw [show 0+x=x by grind]]
    exact a
  obtain ⟨P,T,V,W,z⟩ := physical hc a i (le_refl _) zero_lt_one unit (fun _ _ => rfl)
  let M := centerProfile P T p.model.X q.model.X
  have h := centerCriterion hc z.mean z.factors.s z.factors.spos p.model.response q.model.response
  refine ⟨M,h.1,h.2,?_⟩
  intro r hr x
  have eq : (M r).v=val (profile P T V W p.model.X q.model.X) r := by
    obtain ⟨_,s,v,y⟩ := z.identify r hr
    obtain ⟨_,_,_,_,j,k,_⟩ := a.traces hr
    simp only [M,centerProfile,val,profile,YLow.mean,YLow.interval,junction,YLow.add,times,rate]
    rw [v,y,j,k,s]
    grind
  have m : Mean w w₁ w₂ 0 1 L₁ L₂ r (M r).v := by
    rw [eq]
    by_cases l : r=0
    · subst r
      rw [originValue p q hc (le_refl _) zero_lt_one unit a i z]
      exact originMean hc speed d e (le_refl _) zero_lt_one unit
    exact positiveMean p q hc (le_refl _) zero_lt_one unit a i z (by grind)
  exact ⟨fun y => only hc speed d e (le_refl _) zero_lt_one unit hr y m,
    fun t => by rw [t]; exact m⟩

#print axioms center
end Short.Angle
