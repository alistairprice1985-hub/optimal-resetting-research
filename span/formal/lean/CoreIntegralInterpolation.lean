import CoreIntegralSquare
import CoreIntegralMain

/-! Existence and uniqueness of the normalized interpolation test. -/
noncomputable section
open Polynomial
namespace BrownianSpan.Layout
open BrownianSpan.Obstruction
variable {n : ℕ} {d : Layout n} {a B s : ℝ}

theorem Edges.leftMem (e : d.Edges a B) : a ∈ d.tailSites := by
  simpa [tailSites] using e.left

theorem Edges.rightMem (e : d.Edges a B) : B ∈ d.tailSites := by
  simpa [tailSites] using e.right

theorem Edges.size (e : d.Edges a B) : 2 ≤ n := by
  rw [←d.cardSitesInt]
  exact Finset.one_lt_card.mpr ⟨a,e.leftMem,B,e.rightMem,e.ab.ne⟩

theorem Edges.testExists (e : d.Edges a B) (hs : s < 1) :
    ∃ (b : ℝ) (P : ℝ[X]), d.Interpolates a B s b P := by
  obtain ⟨y,hy⟩ := (square hs e.ab e.leftMem e.rightMem).2 (1,0)
  have v := congrArg Prod.fst hy
  have w := congrArg Prod.snd hy
  have m (i : Fin n) : d.x i ∈ d.tailSites :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨y.1,y.2,?_,?_,?_⟩
  · have deg := smallDegree e.ab e.leftMem e.rightMem y.2
    exact deg.trans_le (by rw [d.cardSitesInt])
  · exact fun i => congrFun v ⟨d.x i,m i⟩
  · intro i ai ib
    rw [(gapDeriv _ _ _ _).deriv]
    exact congrFun w ⟨d.x i,Finset.mem_erase.mpr
      ⟨ib.ne,Finset.mem_erase.mpr ⟨ai.ne',m i⟩⟩⟩

theorem Edges.testUnique (e : d.Edges a B) (hs : s < 1)
    {b u : ℝ} {P Q : ℝ[X]} (p : d.Interpolates a B s b P)
    (q : d.Interpolates a B s u Q) : b = u ∧ P = Q := by
  have deg : (P-Q).natDegree < 2*d.tailSites.card - 3 := by
    rw [d.cardSitesInt]
    exact (natDegree_sub_le _ _).trans_lt (max_lt p.deg q.deg)
  have v : ∀ t ∈ d.tailSites, probe s (b-u) (P-Q) t = 0 := by
    apply d.atSites (Q:=fun t => probe s (b-u) (P-Q) t = 0)
    intro i
    have m := p.hits i
    have n := q.hits i
    simp only [probe,source,eval_sub] at m n ⊢
    linarith only [m,n]
  have w : ∀ t ∈ d.tailSites, t ≠ a → t ≠ B →
      probe s (s*(b-u)) ((P-Q)-derivative (P-Q)) t = 0 := by
    apply d.atSites (Q:=fun t => t ≠ a → t ≠ B →
      probe s (s*(b-u)) ((P-Q)-derivative (P-Q)) t = 0)
    intro i ha hb
    have ai := (e.lo i).lt_of_ne ha.symm
    have ib := (e.top i).lt_of_ne hb
    have m := p.tangent i ai ib
    have n := q.tangent i ai ib
    rw [(gapDeriv _ _ _ _).deriv] at m n
    simp only [probe,source,map_sub,eval_sub] at m n ⊢
    linarith only [m,n]
  obtain ⟨hz,hp⟩ := homogeneous hs e.ab e.leftMem e.rightMem deg v w
  exact ⟨sub_eq_zero.mp hz,sub_eq_zero.mp hp⟩

#print axioms Edges.testExists
#print axioms Edges.testUnique
end BrownianSpan.Layout
