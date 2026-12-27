import SemigroupTrialSuccess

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

variable {E D:Type} [MeasurableSpace E] [MeasurableSpace D]
variable {μ:Measure E} [IsProbabilityMeasure μ] {ρ:Measure D} [IsProbabilityMeasure ρ]
variable {A:ℝ→E→X} {B:ℝ→D→X} {α:E→ℝ} {β:D→ℝ}
variable {d:E→ℝ×Ω×E} {d':D→ℝ×Ω×D} {k n m:ℕ}

/-- Criterion for the independent product of identical laws. -/
def Boxes (ρ:Measure D) (L₀:Measure (ℕ→D)) :=
  ∀ s:Finset ℕ,∀ t:ℕ→Set D,(∀ i,MeasurableSet (t i)) →
    L₀ (Set.pi (↑s) t)=∏ i ∈ s,ρ (t i)

def prepend (w:D×(ℕ→D)) : ℕ→D
  | 0=>w.1
  | n+1=>w.2 n

def uncons (w:ℕ→D):=(w 0,fun n:ℕ=>w (n+1))

theorem measurablePrepend : Measurable (prepend (D:=D)) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero=>exact measurable_fst
  | succ n=>exact (measurable_pi_apply _).comp measurable_snd

theorem measurableUncons : Measurable (uncons (D:=D)) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ (fun _=>measurable_pi_apply _))

theorem skipFirst (s:Finset ℕ) : ∃u:Finset ℕ,s.erase 0=u.image Nat.succ := by
  refine ⟨(s.erase 0).image Nat.pred,?_⟩
  rw [Finset.image_image]
  exact (Finset.image_congr (f:=Nat.succ ∘ Nat.pred) (g:=id) (s:=s.erase 0)
    (fun n i=>Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp i).1))).trans
    Finset.image_id |>.symm

theorem preimageBox (s:Finset ℕ) (t:ℕ→Set D) (u:Finset ℕ)
    (y:s.erase 0=u.image Nat.succ) :
    prepend ⁻¹' (Set.pi (↑s) t)=(if 0∈s then t 0 else univ) ×ˢ
      Set.pi (↑u) (fun n=>t (n+1)) := by
  have b (n:ℕ):n+1∈s ↔ n∈u:=by
    have d:=Finset.ext_iff.mp y (n+1)
    simpa using d
  ext w
  simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod]
  constructor
  · intro h
    refine ⟨?_,fun n g=>h _ ((b n).mpr g)⟩
    split
    · rename_i i
      exact h 0 i
    exact mem_univ _
  rintro ⟨k,m⟩ n i
  cases n with
  | zero=>
    rw [if_pos i] at k
    exact k
  | succ n=>exact m _ ((b n).mp i)

theorem Boxes.prepend {L₀:Measure (ℕ→D)} [IsProbabilityMeasure L₀]
    (h:Boxes ρ L₀) : Boxes ρ ((ρ.prod L₀).map Transition.prepend) := by
  intro s t m
  obtain ⟨u,y⟩:=skipFirst s
  rw [Measure.map_apply measurablePrepend (.pi (Finset.countable_toSet s) (fun i _=>m i)),
    preimageBox s t u y,Measure.prod_prod,h _ _ (fun n=>m _)]
  have w:(∏ n∈u,ρ (t (n+1)))=∏ n∈s.erase 0,ρ (t n):=by
    rw [y,Finset.prod_image (Nat.succ_injective.injOn)]
  rw [w]
  split
  · rename_i i
    exact Finset.mul_prod_erase s (fun n=>ρ (t n)) i
  rename_i i
  rw [measure_univ,one_mul,Finset.erase_eq_of_notMem i]

theorem Boxes.uncons {L₀:Measure (ℕ→D)} [IsProbabilityMeasure L₀]
    (h:Boxes ρ L₀) (k:∀L':Measure (ℕ→D),Boxes ρ L' → L'=L₀) :
    MeasurePreserving Transition.uncons L₀ (ρ.prod L₀) := by
  refine ⟨measurableUncons,?_⟩
  have g:Transition.uncons ∘ Transition.prepend (D:=D)=id:=by
    funext w
    rfl
  have d:=k _ h.prepend
  calc
    L₀.map Transition.uncons=((ρ.prod L₀).map Transition.prepend).map Transition.uncons :=
      congrArg (Measure.map Transition.uncons) d.symm
    _= _ := by rw [Measure.map_map measurableUncons measurablePrepend,g,Measure.map_id]

#print axioms Boxes.uncons

end RealRestart.Transition

