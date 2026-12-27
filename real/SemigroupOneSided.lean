import SemigroupUpcross
import Mathlib.Topology.Order.LeftRightNhds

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

def afterQ (s:ℝ) : Filter QTime := Filter.comap timeOf (𝓝[>] s)
def beforeQ (s:ℝ) : Filter QTime := Filter.comap timeOf (𝓝[<] s)

theorem afterEventually :
    (∀ᶠ q in afterQ s,p q) ↔ ∃u:ℝ,s<u ∧ ∀ q:QTime,s<timeOf q → timeOf q<u → p q := by
  change {q|p q}∈Filter.comap timeOf (𝓝[>] s) ↔ _
  rw [Filter.mem_comap]
  constructor
  · rintro ⟨A,h,v⟩
    obtain ⟨u,i,w⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp h
    exact ⟨u,i,fun q c d=>v (show timeOf q∈A from w ⟨c,d⟩)⟩
  rintro ⟨u,i,w⟩
  exact ⟨Set.Ioo s u,mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u,i,Set.Subset.rfl⟩,
    fun q h=>w q h.1 h.2⟩

theorem beforeEventually :
    (∀ᶠ q in beforeQ s,p q) ↔ ∃u:ℝ,u<s ∧ ∀ q:QTime,u<timeOf q → timeOf q<s → p q := by
  change {q|p q}∈Filter.comap timeOf (𝓝[<] s) ↔ _
  rw [Filter.mem_comap]
  constructor
  · rintro ⟨A,h,v⟩
    obtain ⟨u,i,w⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp h
    exact ⟨u,i,fun q c d=>v (show timeOf q∈A from w ⟨c,d⟩)⟩
  rintro ⟨u,i,w⟩
  exact ⟨Set.Ioo u s,mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨u,i,Set.Subset.rfl⟩,
    fun q h=>w q h.1 h.2⟩

theorem afterNonempty (i:0≤s) : (afterQ s).NeBot := by
  constructor
  intro h
  obtain ⟨u,k,w⟩:=afterEventually (s:=s) (p:=fun _=>False) |>.mp (by rw [h];simp)
  obtain ⟨q,j,l⟩:=betweenTime i k
  exact w q j l

theorem beforeNonempty (i:0<s) : (beforeQ s).NeBot := by
  constructor
  intro h
  obtain ⟨u,k,w⟩:=beforeEventually (s:=s) (p:=fun _=>False) |>.mp (by rw [h];simp)
  obtain ⟨q,j,l⟩:=betweenTime (le_max_right u 0) (max_lt k i)
  exact w q (lt_of_le_of_lt (le_max_left _ _) j) l

theorem afterOften (h:∃ᶠ q in afterQ s,p q) (k:s<r) :
    ∃ q:QTime,s<timeOf q ∧ timeOf q<r ∧ p q := by
  by_contra! v
  exact h (afterEventually.mpr ⟨r,k,v⟩)

theorem beforeOften (h:∃ᶠ q in beforeQ s,p q) (k:r<s) :
    ∃ q:QTime,r<timeOf q ∧ timeOf q<s ∧ p q := by
  by_contra! v
  exact h (beforeEventually.mpr ⟨r,k,v⟩)

theorem clusterConverges {L:Filter QTime} [L.NeBot]
    (v:∀ x y,MapClusterPt x L V → MapClusterPt y L V → x=y) :
    ∃ x,Tendsto V L (𝓝 x) := by
  obtain ⟨x,w⟩:=exists_clusterPt_of_compactSpace (Filter.map V L)
  refine ⟨x,?_⟩
  intro D d
  obtain ⟨E,l,h,i⟩:=mem_nhds_iff.mp d
  apply Filter.mem_of_superset _ l
  by_contra z
  have p:∃ᶠ q in L,V q∈Eᶜ:=by
    intro u
    exact z (show ∀ᶠ q in L,V q∈E from u.mono (fun _ h=>not_not.mp h))
  obtain ⟨y,g,k⟩:=h.isClosed_compl.isCompact.exists_mapClusterPt_of_frequently p
  exact g ((v x y w k) ▸ i)

#print axioms clusterConverges

end RealRestart.Transition

