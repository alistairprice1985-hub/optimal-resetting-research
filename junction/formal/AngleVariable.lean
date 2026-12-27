import AngleKernel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r q : R} {F P S V W x y : Jet R}
open Short.Phys
variable {a b c : R} {w : R → R}

theorem cosDominates (hc : CompleteUnit R) (s : Speed 1 w) (hb : Inside 1 b) :
    cost w b ≤ b*base w b := by
  have p : Regular (wt w (mono 0)) := prod s.regular (regularMono _)
  have q : Regular (wt w (mono 1)) := prod s.regular (regularMono _)
  have l : Below b (wt w (mono 1)) (scale b (wt w (mono 0))) := by
    intro x hx
    have k := s.floor x ⟨hx.1,le_trans hx.2 hb.2⟩
    have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ w x by grind)
    unfold scale wt mono
    rw [Semiring.pow_succ,Semiring.pow_zero]
    grind
  exact (integration hc b).compare (prim hc q) (prim hc p)
    ((integration hc b).compare q p l) b (endpoint hb.1)

noncomputable def slopeI (w : R → R) := I (wt w (mono 1))

theorem costD (hc : CompleteUnit R) (s : Regular w) :
    D (cost w) (slopeI w) ∧ D (slopeI w) (wt w (mono 1)) ∧
    cost w 0=0 ∧ slopeI w 0=0 := by
  obtain ⟨i,u⟩ := ftc hc (show Regular (wt w (mono 1)) from prod s (regularMono _))
  obtain ⟨j,v⟩ := ftc hc (show Regular (I (wt w (mono 1))) from ⟨_,u⟩)
  exact ⟨v,u,j,i⟩

theorem costSlope (hc : CompleteUnit R) (s : Speed 1 w) (hb : Inside 1 b) :
    cost w b ≤ b*slopeI w b := by
  obtain ⟨u,v,z,i⟩ := costD hc s.regular
  have bnd := compareOn hc u (scaled (slopeI w b) D.id) (le_refl _) hb.1 (by
    intro x l h
    have t := rise hc v l h (by
      intro y p q
      have k := s.floor _ ⟨le_trans l p,le_trans q hb.2⟩
      exact mul_nonneg (le_trans zero_le_one k) (High.pow_nn (le_trans l p) 1))
    unfold scale
    grind)
  unfold scale at bnd
  grind

/-- Compare b*c*cost(b+t) with c*(b+t)*cost(b)+b*cost_suffix(t)
by checking their values, first derivatives and ordered curvatures. -/
theorem throughDominates (hc : CompleteUnit R) (s : Speed 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    weight w b c ≤ b*c*cost w 1 := by
  let u := fun x => w (b+x)
  obtain ⟨f,g,_,_⟩ := costD hc s.regular
  obtain ⟨d,e,z,i⟩ := costD hc (show Regular u from (suffix s hb unit).regular)
  have init := mul_le_mul_of_nonneg_left (costSlope hc s (show Inside 1 b from
    ⟨hb,by grind⟩)) (le_of_lt hl)
  have first : Below c (fun t => c*cost w b+b*slopeI u t)
      (fun t => b*c*slopeI w (b+t)) := by
    apply compareD hc ((D.const (c*cost w b)).add (scaled b e)) (scaled (b*c) (shiftD g hb))
    · unfold scale
      simp only [i,show b+0=b by grind]
      grind
    intro x hx
    obtain ⟨l,t⟩ := hx
    have j := s.floor (b+x) ⟨by grind,by grind⟩
    have h := mul_le_mul_of_nonneg_left t hb
    have m := congrArg (fun y => y*x) unit
    dsimp only at m
    have n : x ≤ c*(b+x) := by grind
    have r := mul_le_mul_of_nonneg_left n
      (mul_nonneg hb (le_trans zero_le_one j))
    simp only [scale,wt,mono,u,Semiring.pow_succ,Semiring.pow_zero]
    grind
  have k := compareOn hc ((scaled (c*cost w b) ((D.const b).add D.id)).add (scaled b d))
    (scaled (b*c) (shiftD f hb)) (le_refl _) (le_of_lt hl) (by
      intro x l t
      have := first x ⟨l,t⟩
      simp only [scale]
      grind)
  simp only [scale,unit,show b+0=b by grind,z] at k
  change cost w b*c+b*cost u c ≤ _
  grind

theorem variableCertificate (hc : CompleteUnit R) (s : Speed 1 w)
    (hb : 0 < b) (hl : 0 < c) (unit : b+c=1)
    (limit : a*b*c ≤ 6*weight w b c) : Certificate w b c a := by
  have d := throughDominates hc s (le_of_lt hb) hl unit
  have j := mul_le_mul_of_nonneg_right (cosDominates hc s
    (show Inside 1 b from ⟨le_of_lt hb,by grind⟩)) (le_of_lt hl)
  refine ⟨?_,?_,limit⟩
  · apply YLow.cancel (mul_pos hb hl)
    grind
  apply YLow.cancel hb
  unfold weight at limit
  grind

#print axioms variableCertificate
end Short.Angle
