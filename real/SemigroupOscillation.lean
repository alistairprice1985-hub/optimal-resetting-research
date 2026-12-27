import SemigroupCrossBound
import SemigroupOneSided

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

theorem appendCross (v:Crosses Z a b n G) (h:∀ r∈G,r < i) (k:i<j)
    (l:Z i≤a) (e:b≤Z j) : Crosses Z a b (n+1) (insert i (insert j G)) := by
  rw [Crosses]
  refine ⟨i,by simp,j,by simp,k,l,e,v.mono ?_⟩
  intro q d
  exact Finset.mem_filter.mpr ⟨by simp [d],h q d⟩

theorem afterCross (l:∃ᶠ q in afterQ s,Z q≤a) (h:∃ᶠ q in afterQ s,b≤Z q)
    (n:ℕ) (u:ℝ) (i:s<u) : ∃ G,Crosses Z a b n G ∧ ∀ q∈G,timeOf q<u := by
  induction n generalizing u with
  | zero => exact ⟨∅,trivial,by simp⟩
  | succ n ih =>
    obtain ⟨y,j,k,g⟩:=afterOften h i
    obtain ⟨x,d,e,p⟩:=afterOften l j
    obtain ⟨G,w,v⟩:=ih (timeOf x) d
    refine ⟨insert x (insert y G),appendCross w (fun q b=>ltTime.mp (v q b)) (ltTime.mp e) p g,?_⟩
    intro q z
    simp only [Finset.mem_insert] at z
    rcases z with rfl|rfl|f
    · exact e.trans k
    · exact k
    exact (v q f).trans (e.trans k)

theorem beforeCross (l:∃ᶠ q in beforeQ s,Z q≤a) (h:∃ᶠ q in beforeQ s,b≤Z q)
    (n:ℕ) : ∃ G,Crosses Z a b n G ∧ ∀ q∈G,timeOf q<s := by
  induction n with
  | zero => exact ⟨∅,trivial,by simp⟩
  | succ n ih =>
    obtain ⟨G,w,v⟩:=ih
    have b:∃u:ℝ,u<s ∧ ∀ q∈G,timeOf q≤u:=by
      by_cases p:G.Nonempty
      · exact ⟨_,v _ (G.max'_mem p),fun _ g=>leTime.mpr (Finset.le_max' _ _ g)⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp p]
      exact ⟨s-1,by grind,by simp⟩
    obtain ⟨u,j,k⟩:=b
    obtain ⟨x,d,e,p⟩:=beforeOften l j
    obtain ⟨y,m,t,g⟩:=beforeOften h e
    refine ⟨insert x (insert y G),appendCross w (fun q b=>ltTime.mp ((k q b).trans_lt d)) (ltTime.mp m) p g,?_⟩
    intro q z
    simp only [Finset.mem_insert] at z
    rcases z with rfl|rfl|f
    · exact e
    · exact t
    exact v q f

structure Separators (H:ι→X→ℝ) : Prop where
  continuous : ∀ i,Continuous (H i)
  positive : ∀ i x,0≤H i x
  separates : ∀ x y:X,(∀ i,H i x=H i y) → x=y

def Limited (H:ι→X→ℝ) (V:QTime→X) :=
  ∀ i,∀ a b:ℚ,0≤(a:ℝ) → (a:ℝ)<b → BoundedCrossings (fun t=>H i (V t)) a b

theorem Separators.uniqueCluster {L:Filter QTime} (j:Separators H) (p:Limited H V)
    (d:∀ (Z:QTime→ℝ) (a b:ℝ),(∃ᶠ q in L,Z q≤a) →
      (∃ᶠ q in L,b≤Z q) → ∀ n,∃ G,Crosses Z a b n G)
    (g:MapClusterPt x L V) (h:MapClusterPt y L V) : x=y := by
  have k {x y:X} (g:MapClusterPt x L V) (h:MapClusterPt y L V) (i:ι) : H i y≤H i x:=by
    by_contra! w
    obtain ⟨a,e,f⟩:=exists_rat_btwn w
    obtain ⟨b,r,u⟩:=exists_rat_btwn f
    have c:=j.continuous i
    have l:∃ᶠ q in L,H i (V q)≤a:=g.frequently
      ((c.continuousAt.eventually (gt_mem_nhds e)).mono (fun _ v=>le_of_lt v))
    have m:∃ᶠ q in L,(b:ℝ)≤H i (V q):=h.frequently
      ((c.continuousAt.eventually (lt_mem_nhds u)).mono (fun _ v=>le_of_lt v))
    obtain ⟨n,z⟩:=p i a b ((j.positive _ _).trans e.le) r
    obtain ⟨G,v⟩:=d (fun t=>H i (V t)) _ _ l m (n+1)
    exact z G v
  exact j.separates x y (fun i=>le_antisymm (k h g i) (k g h i))

theorem Limited.right (p:Limited H V) (j:Separators H) (i:0≤s) :
    ∃ x,Tendsto V (afterQ s) (𝓝 x) := by
  letI:=afterNonempty i
  apply clusterConverges
  intro x y
  apply j.uniqueCluster p
  intro Z a b l h n
  obtain ⟨G,w,_⟩:=afterCross l h n (s+1) (by grind)
  exact ⟨G,w⟩

theorem Limited.left (p:Limited H V) (j:Separators H) (i:0<s) :
    ∃ x,Tendsto V (beforeQ s) (𝓝 x) := by
  letI:=beforeNonempty i
  apply clusterConverges
  intro x y
  apply j.uniqueCluster p
  intro Z a b l h n
  obtain ⟨G,w,_⟩:=beforeCross l h n
  exact ⟨G,w⟩

#print axioms Limited.left
#print axioms Limited.right

end RealRestart.Transition

