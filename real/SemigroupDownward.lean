import SemigroupCrossBound

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology
variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω}
variable {a b:ℝ} {n k:ℕ}

variable {G D:Finset QTime} {J:QTime→MeasurableSpace Ω} {Z:QTime→Ω→ℝ} {i j t u:QTime}

open scoped Classical
variable {A B:Set Ω} {R ξ:Ω→ℝ}

def dip (Z:QTime→Ω→ℝ) (a:ℝ) (G:Finset QTime) : Set Ω :=
  {ω|∃ q∈G,Z q ω≤a}

theorem dipMono (Z:QTime→Ω→ℝ) (a:ℝ) : Monotone (dip Z a) := by
  rintro G D h ω ⟨q,d,v⟩
  exact ⟨q,h d,v⟩

theorem dipInsert (Z:QTime→Ω→ℝ) (a:ℝ) (G:Finset QTime) (t:QTime) :
    dip Z a (insert t G)=dip Z a G ∪ ({ω|Z t ω≤a} \ dip Z a G) := by
  ext ω
  simp only [dip,mem_setOf_eq,Finset.mem_insert,mem_union]
  grind

theorem Decreasing.dipMeasurable (p:Decreasing π J Z) (a:ℝ) (u:QTime)
    (l:∀ v∈G,v≤u) : MeasurableSet[J u] (dip Z a G) := by
  have hz:=p.adapted
  have hj:=p.growing
  letI : MeasurableSpace Ω:=J u
  induction G using Finset.induction_on with
  | empty =>
    have z:dip Z a ∅=∅:=by simp [dip]
    rw [z]
    exact MeasurableSet.empty
  | @insert t G _ ih =>
    have m:Measurable (Z t):=(hz _).mono (hj (l _ (Finset.mem_insert_self _ _))) le_rfl
    have v:=ih (fun r h=>l r (Finset.mem_insert_of_mem h))
    rw [dipInsert]
    exact v.union ((measurableSet_le m measurable_const).diff v)

variable [IsProbabilityMeasure π]

theorem Decreasing.dipIntegral (p:Decreasing π J Z) (a:ℝ) (u:QTime)
    (l:∀ v∈G,v≤u) : (∫ ω in dip Z a G,Z u ω ∂π)≤π.real (dip Z a G)*a := by
  induction G using Finset.induction_on_max with
  | h0 => simp [dip]
  | step t G y ih =>
    have k:=l t (Finset.mem_insert_self _ _)
    have d:=p.dipMeasurable (G:=G) a t (fun q h=>(y _ h).le)
    let A: Set Ω:={ω|Z t ω≤a} \ dip Z a G
    have v:MeasurableSet[J t] A:=by
      have hz:=p.adapted t
      letI : MeasurableSpace Ω:=J t
      exact (measurableSet_le hz measurable_const).diff d
    have m:MeasurableSet A:=p.ambient _ _ v
    have b:Disjoint (dip Z a G) A:=disjoint_sdiff_self_right
    have w:=setIntegral_mono_on (p.finite t).integrableOn
      (integrable_const a).integrableOn m (fun ω r=>r.1)
    rw [setIntegral_const,smul_eq_mul] at w
    rw [dipInsert,setIntegral_union b m (p.finite u).integrableOn (p.finite u).integrableOn,
      measureReal_union b m,add_mul]
    exact add_le_add (ih (fun q g=>l q (Finset.mem_insert_of_mem g))) ((p.super _ _ k _ v).trans w)

theorem Decreasing.dipBound (p:Decreasing π J Z) (h:0≤a) (g:0<b)
    (u:QTime) (l:∀ v∈G,v≤u) :
    π.real (dip Z a G ∩ {ω|b≤Z u ω})≤a/b := by
  let D:=dip Z a G ∩ {ω|b≤Z u ω}
  have v:MeasurableSet (dip Z a G):=p.ambient _ _ (p.dipMeasurable _ _ l)
  have m:MeasurableSet D:=v.inter (measurableSet_le measurable_const (p.measurable u))
  have y:=setIntegral_mono_on (integrable_const b).integrableOn
    (p.finite u).integrableOn m (fun ω r=>r.2)
  rw [setIntegral_const,smul_eq_mul] at y
  apply (le_div_iff₀ g).mpr
  refine y.trans ?_
  have w:=(p.dipIntegral a u l)
  have k:π.real (dip Z a G)≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact le_trans (setIntegral_mono_set (p.finite u).integrableOn
    (ae_of_all _ (p.nonnegative _)) (Set.inter_subset_left.eventuallyLE))
    (w.trans (mul_le_of_le_one_left h k))

#print axioms Decreasing.dipBound

end RealRestart.Transition

