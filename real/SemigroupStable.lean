import SemigroupTranslated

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
variable {ι:Type} {r ε δ s t u v h z:ℝ} {Q R:ℝ→(X→ℝ)→X→ℝ} {a o x:X}
variable {F:ι→X→ℝ} {l:Filter ι} {σ:ι→ℝ} {q:ℝ→X→ℝ}

theorem Operator.sub (p:Operator P) (i:Continuous f) (j:Continuous g) (x:X) :
    P (fun y=>f y-g y) x=P f x-P g x := by
  have q:=p.affine f g i j (-1) x
  simpa [sub_eq_add_neg] using q

theorem Operator.const (p:Operator P) (v:ℝ) (x:X) :
    P (fun _=>v) x=v := by
  have y:=p.mul (f:=fun _=>1) continuous_const v x
  simpa only [p.one,mul_one] using y

theorem Operator.contract (p:Operator P) (i:Continuous f) (j:Continuous g)
    (w:∀x,|f x-g x|≤ε) (x:X) : |P f x-P g x|≤ε := by
  have y:=p.mono (i.sub j) (continuous_const (y:=ε))
    (fun x=>(abs_le.mp (w x)).2) x
  have z:=p.mono (continuous_const (y:=-ε)) (i.sub j)
    (fun x=>(abs_le.mp (w x)).1) x
  rw [p.sub i j,p.const] at y z
  exact abs_le.mpr ⟨z,y⟩

def UniformAt (F:ι→X→ℝ) (l:Filter ι) (f:X→ℝ) :=
  ∀ε:ℝ,0<ε → ∀ᶠ i in l,∀ x,|F i x-f x|≤ε

/-- Markov action on a compact space with strong continuity of its orbits. -/
structure Stable (Q:ℝ→(X→ℝ)→X→ℝ) (a:X) : Prop extends Family Q a where
  modulus : ∀f:X→ℝ,Continuous f → ∀L ε:ℝ,0≤L → 0<ε →
    ∃δ:ℝ,0<δ ∧ ∀s t:ℝ,0≤s → s≤L → 0≤t → t≤L → |s-t|≤δ →
      ∀x:X,|Q s f x-Q t f x|≤ε

theorem Stable.approach (p:Stable Q a) (j:Continuous f) (i:0≤s)
    (k:Tendsto σ l (𝓝 s)) (n:∀ᶠ i in l,0≤σ i) :
    UniformAt (fun u=>Q (σ u) f) l (Q s f) := by
  intro ε b
  obtain ⟨δ,h,w⟩:=p.modulus f j (s+1) ε (by grind) b
  filter_upwards [n,Metric.tendsto_nhds.mp k (min 1 δ) (lt_min zero_lt_one h)] with z y e
  rw [Real.dist_eq,lt_min_iff,abs_lt] at e
  exact w _ _ y (by grind) i (by grind) e.2.le

theorem Stable.tends (p:Stable Q a) (j:Continuous f) (i:0≤s)
    (k:Tendsto σ l (𝓝 s)) (n:∀ᶠ i in l,0≤σ i) (x:X) :
    Tendsto (fun u=>Q (σ u) f x) l (𝓝 (Q s f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε b
  filter_upwards [p.approach j i k n (ε/2) (half_pos b)] with u y
  rw [Real.dist_eq]
  exact (y x).trans_lt (half_lt_self b)

theorem Stable.orbit (p:Stable Q a) (j:Continuous f) (x:X) :
    ContinuousOn (fun t=>Q t f x) (Set.Ici 0) := by
  intro s i
  exact p.tends j i (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin x

theorem Stable.moving (p:Stable Q a) (j:Continuous f) (i:0≤s)
    (k:Tendsto σ l (𝓝 s)) (n:∀ᶠ i in l,0≤σ i)
    (d:∀ᶠ i in l,Continuous (F i)) (y:UniformAt F l f) (x:X) :
    Tendsto (fun u=>Q (σ u) (F u) x) l (𝓝 (Q s f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε b
  have u:=half_pos (half_pos b)
  filter_upwards [n,d,y _ u,p.approach j i k n _ u] with t h c w e
  have q:=abs_le.mp ((p.op _ h).contract c j w x)
  have z:=abs_le.mp (e x)
  rw [Real.dist_eq,abs_lt]
  grind

#print axioms Stable.moving

end RealRestart.Transition

