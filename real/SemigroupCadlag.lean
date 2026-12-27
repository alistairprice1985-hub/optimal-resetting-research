import SemigroupOscillation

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

variable {G D:Finset QTime} {Z:QTime→ℝ} {i j t u:QTime}

variable {s r u':ℝ} {p:QTime→Prop} {V:QTime→X} {x y:X}

variable {ι:Type} {H:ι→X→ℝ}

open scoped Classical

/-- Right limit along nonnegative rational times. -/
def extendRight (V:QTime→X) (s:ℝ) :=
  if h:∃ x,Tendsto V (afterQ s) (𝓝 x) then Classical.choose h else V ⟨0,by simp⟩

/-- Right-continuity on [0,∞) and left limits at every strictly positive time. -/
structure Cadlag (W:ℝ→X) : Prop where
  right : ∀ s:ℝ,0≤s → Tendsto W (𝓝[>] s) (𝓝 (W s))
  left : ∀ s:ℝ,0<s → ∃ x:X,Tendsto W (𝓝[<] s) (𝓝 x)

theorem Limited.extendsAt (p:Limited H V) (j:Separators H) (i:0≤s) :
    Tendsto V (afterQ s) (𝓝 (extendRight V s)) := by
  have e:=p.right j i
  rw [extendRight,dif_pos e]
  exact Classical.choose_spec e

theorem Limited.tendsRight (p:Limited H V) (j:Separators H) (i:0≤s) :
    Tendsto (extendRight V) (𝓝[>] s) (𝓝 (extendRight V s)) := by
  intro D h
  obtain ⟨E,v,c,b⟩:=exists_mem_nhds_isClosed_subset h
  obtain ⟨r,z,k⟩:=afterEventually.mp ((p.extendsAt j i).eventually (eventually_mem_set.mpr v))
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨r,z,?_⟩
  intro t d
  have u:=i.trans d.1.le
  letI:=afterNonempty u
  exact b (c.mem_of_tendsto (p.extendsAt j u)
    (afterEventually.mpr ⟨r,d.2,fun q g w=>k q (d.1.trans g) w⟩))

theorem Limited.tendsLeft (p:Limited H V) (j:Separators H) (i:0<s)
    (l:Tendsto V (beforeQ s) (𝓝 x)) : Tendsto (extendRight V) (𝓝[<] s) (𝓝 x) := by
  intro D h
  obtain ⟨E,v,c,b⟩:=exists_mem_nhds_isClosed_subset h
  obtain ⟨r,z,k⟩:=beforeEventually.mp (l.eventually (eventually_mem_set.mpr v))
  apply mem_nhdsLT_iff_exists_Ioo_subset.mpr
  refine ⟨max r 0,max_lt z i,?_⟩
  intro t d
  have u:0≤t:=(le_max_right r 0).trans d.1.le
  have y:r<t:=(le_max_left r 0).trans_lt d.1
  letI:=afterNonempty u
  exact b (c.mem_of_tendsto (p.extendsAt j u)
    (afterEventually.mpr ⟨s,d.2,fun q g w=>k q (y.trans g) w⟩))

theorem Limited.cadlag (p:Limited H V) (j:Separators H) : Cadlag (extendRight V) := by
  refine ⟨fun _ h=>p.tendsRight j h,?_⟩
  intro s i
  obtain ⟨x,w⟩:=p.left j i
  exact ⟨x,p.tendsLeft j i w⟩

#print axioms Limited.cadlag

end RealRestart.Transition

