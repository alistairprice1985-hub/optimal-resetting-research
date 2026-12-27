import SemigroupStable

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

theorem InitialDerivative.shift (d:InitialDerivative R f g) (p:Stable R a)
    (e:Continuous f) (k:Continuous g) (i:0≤s) :
    InitialDerivative R (R s f) (R s g) := by
  intro ε b
  obtain ⟨δ,y,w⟩:=d _ b
  refine ⟨δ,y,?_⟩
  intro h j z x
  have m:=p.op _ i
  have u:=m.contract ((p.op _ j.le).continuous _ e)
    (e.add (continuous_const.mul k)) (fun t=>abs_le.mpr (w _ j z t)) x
  change |R s (R h f) x-R s (fun y=>f y+h*g y) x|≤h*ε at u
  rw [m.affine _ _ e k,←p.compose _ _ j.le i f e,add_comm h s,p.compose _ _ i j.le f e] at u
  exact abs_le.mp u

theorem InitialDerivative.finiteStep (d:InitialDerivative R f g) (p:Stable R a)
    (e:Continuous f) (k:Continuous g) (b:0<ε) :
    ∃δ:ℝ,0<δ ∧ ∀s h:ℝ,0≤s → 0<h → h≤δ → ∀x:X,
      |R (s+h) f x-(R s f x+h*R s g x)|≤h*ε := by
  obtain ⟨δ,y,w⟩:=d _ b
  refine ⟨δ,y,?_⟩
  intro s h i j z x
  have m:=p.op _ i
  have u:=m.contract ((p.op _ j.le).continuous _ e)
    (e.add (continuous_const.mul k)) (fun t=>abs_le.mpr (w _ j z t)) x
  change |R s (R h f) x-R s (fun y=>f y+h*g y) x|≤h*ε at u
  rw [m.affine _ _ e k,←p.compose _ _ j.le i f e,add_comm h s] at u
  exact u

def reverseSlope (R:ℝ→(X→ℝ)→X→ℝ) (f:X→ℝ) (v h:ℝ) (x:X):=
  h⁻¹*(R v f x-R (v-h) f x)

theorem slopeEstimate {m n y:ℝ} (i:0<h) (d:|m-(n+h*y)|≤h*ε) :
    |h⁻¹*(m-n)-y|≤ε := by
  rw [abs_le] at d ⊢
  have z:=mul_inv_cancel₀ i.ne'
  have q:h*(h⁻¹*(m-n)-y)=m-n-h*y:=by rw [mul_sub,←mul_assoc,z,one_mul]
  constructor <;> apply (mul_le_mul_iff_right₀ i).mp <;> rw [q] <;> grind

theorem InitialDerivative.backwards (d:InitialDerivative R f g) (p:Stable R a)
    (e:Continuous f) (k:Continuous g) (i:0<v) :
    UniformAt (reverseSlope R f v) (𝓝[≠] 0) (R v g) := by
  intro ε b
  obtain ⟨δ,y,w⟩:=d.finiteStep p e k (half_pos b)
  obtain ⟨η,q,z⟩:=p.modulus g k v _ i.le (half_pos b)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr y) (lt_min i (lt_min y q))),self_mem_nhdsWithin]
    with h a₀ b₀
  have u:h≠0:=b₀
  obtain ⟨l,s⟩:=a₀
  obtain ⟨r,t,j⟩:h<v ∧ h<δ ∧ h<η:=by simpa only [lt_min_iff] using s
  intro x
  unfold reverseSlope
  rcases lt_or_gt_of_ne u with h₀|h₀
  · have a:=w v (-h) i.le (neg_pos.mpr h₀) (by grind) x
    rw [←sub_eq_add_neg] at a
    have c:=slopeEstimate (neg_pos.mpr h₀) a
    rw [inv_neg] at c
    rw [abs_le] at c ⊢
    grind
  have l₀:=sub_nonneg.mpr r.le
  have a:=w (v-h) h l₀ h₀ t.le x
  rw [sub_add_cancel] at a
  have c:=slopeEstimate h₀ a
  have b₁:=z (v-h) v l₀ (by grind) i.le le_rfl (by rw [abs_le];grind) x
  rw [abs_le] at c b₁ ⊢
  grind

#print axioms InitialDerivative.backwards

end RealRestart.Transition

