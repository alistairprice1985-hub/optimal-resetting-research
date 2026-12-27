import SemigroupAtClock

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology ProbabilityTheory
open scoped Classical
variable {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
variable {π:Measure Ω} [IsProbabilityMeasure π] {ν:Measure Λ} [IsProbabilityMeasure ν]
variable {Z:ℝ→Ω→X} {Y:ℝ→Λ→X} {τ:Ω→ℝ} {σ:Λ→ℝ}
variable {K H:ℝ→Kernel X X} {Q R:ℝ→(X→ℝ)→X→ℝ} {q:ℝ→X→ℝ}
variable {r b s t u v z:ℝ} {a o x:X} {G:Finset ℝ} {F:Records X→ℝ}
variable {S T:ℝ→ℝ}

theorem expDensityIoc (i:0<r) (k:0≤s) (F:ℝ→ℝ) :
    (∫ b in Ioc s t,F b ∂expMeasure r)=∫ b in Ioc s t,Real.exp (-r*b)*r*F b := by
  change (∫ b in Ioc s t,F b ∂volume.withDensity (exponentialPDF r))=_
  have m:Measurable (exponentialPDF r):=(measurable_exponentialPDFReal _).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul m
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) F measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro b j
  dsimp only
  rw [exponentialPDF_of_nonneg (k.trans j.1.le),
    ENNReal.toReal_ofReal (mul_nonneg i.le (Real.exp_pos _).le),smul_eq_mul,neg_mul,mul_comm r]

theorem earlyRing (i:0<r) (k:0≤s) (j:s≤t) (x:X) :
    (∫ b in Ioc s t,late Q R q o s t f b x ∂expMeasure r)=
    Real.exp (-r*s)*∫ u in (0:ℝ)..(t-s),resetDensity q r x u*R (t-s-u) f o := by
  let F (b:ℝ):=Real.exp (-r*b)*r*late Q R q o s t f b x
  have y: (∫ u in (0:ℝ)..(t-s),F (u+s))=∫ b in s..t,F b:=by
    rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel]
  rw [expDensityIoc i k,←intervalIntegral.integral_of_le j,←y,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u z
  rw [uIcc_of_le (sub_nonneg.mpr j)] at z
  dsimp only [F,late,resetDensity]
  have a:0≤u:=z.1
  have b:u+s≤t:=le_sub_iff_add_le.mp z.2
  rw [if_pos b,add_sub_cancel_right,max_eq_left a,max_eq_left (sub_nonneg.mpr b),
    show t-(u+s)=t-s-u by grind,show -r*(u+s)=-r*s+-r*u by grind,Real.exp_add]
  grind

theorem RestartPair.clockIntegral (p:RestartPair Q R q r a o) (i:0<r)
    (p₀:Kernels Q K a) (p₁:Kernels R H a) (h:AliveMass K q a)
    (c:Continuous f) (z:f a=0) (k:0≤s) (j:s≤t) (x:X) :
    (∫ b in Ioi s,late Q R q o s t f b x ∂expMeasure r)=Real.exp (-r*s)*R (t-s) f x := by
  letI:=isProbabilityMeasure_expMeasure i
  have m:=p.lateIntegrable i p₀ p₁ h c j x
  have d:Disjoint (Ioc s t) (Ioi t):=Set.disjoint_left.mpr (fun _ l u=>not_lt.mpr l.2 u)
  have w:(∫ b in Ioi t,late Q R q o s t f b x ∂expMeasure r)=Real.exp (-r*t)*Q (t-s) f x:=by
    rw [←expTail i (k.trans j),←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro b y
    exact if_neg (not_le.mpr y)
  rw [←Ioc_union_Ioi_eq_Ioi j,setIntegral_union d measurableSet_Ioi m.integrableOn m.integrableOn,
    w,earlyRing i k j,p.firstReset c z _ (sub_nonneg.mpr j) x]
  rw [show -r*t=-r*s+-r*(t-s) by grind,Real.exp_add]
  grind

#print axioms RestartPair.clockIntegral

end RealRestart.Transition

