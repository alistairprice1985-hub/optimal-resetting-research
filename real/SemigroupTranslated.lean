import SemigroupExcessive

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
variable {Ω ι:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {Y Z:ℝ→Ω→X} {τ:Ω→ℝ} {K:ℝ→Kernel X X} {Q:ℝ→(X→ℝ)→X→ℝ} {a x:X}
variable {s t u z:ℝ} {S:ℝ→ℝ} {B:Set Ω} {H:ι→X→ℝ} {U:X→ℝ}

theorem Kernels.compare (p:Kernels Q K a) (i:0≤t) (h:Continuous f) (j:Continuous g)
    (w:∀ x,f x≤g x) (x:X) : Q t f x≤Q t g x := by
  have y:=p.measures _ i
  letI:=y.toIsMarkovKernel
  rw [←y.integral _ _ h,←y.integral _ _ j]
  exact integral_mono
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) w

theorem Excessive.translate (h:Excessive Q f) (p:Kernels Q K a) (i:0≤s) :
    Excessive Q (Q s f) := by
  have v:=p.op _ i
  refine ⟨v.continuous _ h.continuous,v.positive _ h.continuous h.nonnegative,?_⟩
  intro t k x
  rw [←p.compose s t i k _ h.continuous,add_comm,p.compose t s k i _ h.continuous]
  exact p.compare i ((p.op _ k).continuous _ h.continuous) h.continuous (h.decreases t k) x

def InitialDerivative (Q:ℝ→(X→ℝ)→X→ℝ) (f g:X→ℝ) :=
  ∀ ε:ℝ,0<ε → ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t → t≤δ → ∀ x:X,
    -(t*ε)≤Q t f x-(f x+t*g x) ∧ Q t f x-(f x+t*g x)≤t*ε

/-- The generator value can be recovered from rational translates. -/
theorem InitialDerivative.equal (h:InitialDerivative Q f g) (p:Kernels Q K a)
    (u:Continuous f) {x y:X} (d:∀ q:QTime,Q (timeOf q) f x=Q (timeOf q) f y) : g x=g y := by
  have z:=d ⟨0,by simp⟩
  rw [show timeOf ⟨0,by simp⟩=0 by simp [timeOf],p.initial _ u] at z
  have w (ε:ℝ) (i:0<ε) : -(ε+ε)≤g x-g y ∧ g x-g y≤ε+ε:=by
    obtain ⟨δ,k,v⟩:=h ε i
    obtain ⟨q,l,b⟩:=betweenTime le_rfl k
    have c:=v _ l b.le x
    have f₀:=v _ l b.le y
    rw [d q,z] at c
    constructor <;> apply (mul_le_mul_iff_right₀ l).mp <;> grind
  by_cases e:g x=g y
  · exact e
  rcases lt_or_gt_of_ne e with i|i
  · have r:=w _ (half_pos (half_pos (sub_pos.mpr i)))
    grind
  have r:=w _ (half_pos (half_pos (sub_pos.mpr i)))
  grind

#print axioms InitialDerivative.equal

end RealRestart.Transition

