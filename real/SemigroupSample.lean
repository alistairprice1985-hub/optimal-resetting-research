import SemigroupSpace

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open Short.Vol
def clip (L x:ℝ) := min (max x 0) L

theorem clipInside (h:0≤L) (x:ℝ) : Inside L (clip L x) :=
  ⟨le_min (le_max_right _ _) h,min_le_right _ _⟩

theorem clipEq (p:Inside L x) : clip L x=x := by
  rw [clip,max_eq_left p.1,min_eq_left p.2]

theorem clipBelow (l:0≤L) (p:x≤0) : clip L x=0 := by
  rw [clip,max_eq_right p,min_eq_left l]

theorem clipAbove (p:L≤x) : clip L x=L :=
  min_eq_right (le_trans p (le_max_left _ _))

theorem clipContinuous (L:ℝ) : Continuous (clip L) :=
  (continuous_id.max continuous_const).min continuous_const

theorem edgeIff {f:ℝ→ℝ} : EdgeC L f ↔ ContinuousOn f (Set.Icc 0 L) := by
  rw [Metric.continuousOn_iff]
  constructor
  · intro p x h ε k
    obtain ⟨δ,t,u⟩:=p x h (ε/2) (by grind)
    refine ⟨δ,t,?_⟩
    intro y z v
    rw [Real.dist_eq,abs_lt] at v ⊢
    have :=u y z (by grind) (by grind)
    grind
  intro p x h ε k
  obtain ⟨δ,t,u⟩:=p x h ε k
  refine ⟨δ/2,by grind,?_⟩
  intro y z v w
  have l:=u y z (by rw [Real.dist_eq,abs_lt];grind)
  rw [Real.dist_eq,abs_lt] at l
  grind

def sample (l:Lengths c b d e) (f:Space c b d e → ℝ) : Arbor.Tree ℝ :=
  ⟨fun x=>f (embed (.trunk _ (clipInside l.cp.le x))),
   fun x=>f (embed (.bridge _ (clipInside l.b₀ x))),
   fun x=>f (embed (.back _ (clipInside l.d₀ x))),
   fun x=>f (embed (.side _ (clipInside l.e₀ x)))⟩

theorem sampleGet (l:Lengths c b d e) (f:Space c b d e → ℝ) (o:Spot c b d e) :
    o.get (sample l f)=f (embed o) := by
  cases o with
  | trunk x p | bridge x p | back x p | side x p =>
    dsimp only [Spot.get,sample]
    apply congrArg f
    apply Subtype.ext
    dsimp only [embed,coords]
    rw [clipEq p]

theorem sampleCont (l:Lengths c b d e) {f:Space c b d e → ℝ} (v:Continuous f) :
    CGraph c b d e (sample l f) := by
  apply graphIff.mpr
  refine ⟨edgeIff.mpr ?_,edgeIff.mpr ?_,edgeIff.mpr ?_,edgeIff.mpr ?_,?_,?_,?_⟩
  · exact (v.comp ((clipContinuous c).prodMk continuous_const |>.subtype_mk
      (fun x=>⟨.trunk _ (clipInside l.cp.le x),rfl⟩))).continuousOn
  · exact (v.comp (((continuous_const.add (clipContinuous b)).prodMk continuous_const).subtype_mk
      (fun x=>⟨.bridge _ (clipInside l.b₀ x),rfl⟩))).continuousOn
  · exact (v.comp (((continuous_const.add (clipContinuous d)).prodMk continuous_const).subtype_mk
      (fun x=>⟨.back _ (clipInside l.d₀ x),rfl⟩))).continuousOn
  · exact (v.comp ((continuous_const.prodMk (clipContinuous e)).subtype_mk
      (fun x=>⟨.side _ (clipInside l.e₀ x),rfl⟩))).continuousOn
  · dsimp only [sample]
    apply congrArg f
    apply Subtype.ext
    dsimp only [embed,coords]
    rw [clipAbove le_rfl,clipBelow l.b₀ le_rfl,add_zero]
  · dsimp only [sample]
    apply congrArg f
    apply Subtype.ext
    dsimp only [embed,coords]
    rw [clipAbove le_rfl,clipBelow l.e₀ le_rfl]
  dsimp only [sample]
  apply congrArg f
  apply Subtype.ext
  dsimp only [embed,coords]
  rw [clipAbove le_rfl,clipBelow l.d₀ le_rfl,add_zero]
#print axioms sampleCont

end RealRestart.Transition

