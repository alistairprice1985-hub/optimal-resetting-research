import SemigroupTreeExcessive

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open MeasureTheory ProbabilityTheory Prism.JunctionLink Arbor
variable {κ:ℝ → Kernel (Space c b d e) (Space c b d e)} {l:Lengths c b d e}
variable {w u v:ℝ→ℝ}

open Filter Topology
variable {H J : Arbor.Tree ℝ} {f:Space c b d e→ℝ}

theorem TreeLaw.expose (p:TreeLaw l r W T U κ) (nw:Network c b d e W) (rr:0≤r)
    (h:Continuous f) (z:f (target l)=0) (n:∀ y,0≤f y) :
    ∃ F:QTime→Space c b d e→ℝ,
      (∀ q,Excessive (action l (absorb T)) (F q)) ∧ ∀ x y,(∀q,F q x=F q y) → f x=f y := by
  let V:=sample l f
  have v:C₀ c b d e V:=sampleVanish l h z
  have g:Each c b d e V:=posOf (fun o=>by unfold V;rw [sampleGet];exact n _)
  obtain ⟨H,y,d,_⟩:=p.dynamics.inverse V v.graph
  have e:=p.potentialExcessive nw rr y v.graph g
  refine ⟨fun q=>action l (absorb T) (timeOf q) (graphValue H),
    fun q=>e.translate p.kernels (timeNonneg q),?_⟩
  intro x m k
  have w:=(p.potentialDerivative y d v).equal p.kernels e.continuous k
  obtain ⟨o,rfl⟩:=covered x
  obtain ⟨a,rfl⟩:=covered m
  simp only [graphValueAt l v.graph] at w
  unfold V at w
  rw [sampleGet,sampleGet] at w
  exact neg_injective w

theorem coordinatesPositive (l:Lengths c b d e) (x:Space c b d e) :
    0≤x.val.1 ∧ 0≤x.val.2 := by
  obtain ⟨o,rfl⟩:=covered x
  have c₀:=l.cp.le
  have b₀:=l.b₀
  cases o with
  | trunk x p => exact ⟨p.1,le_rfl⟩
  | bridge x p => exact ⟨add_nonneg c₀ p.1,le_rfl⟩
  | back x p => exact ⟨add_nonneg (add_nonneg c₀ b₀) p.1,le_rfl⟩
  | side x p => exact ⟨c₀,p.1⟩

theorem TreeLaw.criterion (p:TreeLaw l r W T U κ) (nw:Network c b d e W) (rr:0≤r) :
    ∃ H:Bool × QTime→Space c b d e→ℝ,Criterion (action l (absorb T)) (target l)
      H (graphValue U) := by
  obtain ⟨Fx,hx,dx⟩:=p.expose nw rr (f:=fun y=>y.val.1)
    continuous_subtype_val.fst rfl (fun y=>(coordinatesPositive l y).1)
  obtain ⟨Fy,hy,dy⟩:=p.expose nw rr (f:=fun y=>y.val.2)
    continuous_subtype_val.snd rfl (fun y=>(coordinatesPositive l y).2)
  let H (i:Bool × QTime):=if i.1 then Fx i.2 else Fy i.2
  have h (i:Bool × QTime): Excessive (action l (absorb T)) (H i):=by
    unfold H
    split
    · exact hx _
    exact hy _
  have z:Separators H:=by
    refine ⟨fun i=>(h i).continuous,fun i=>(h i).nonnegative,?_⟩
    intro x y v
    exact Subtype.ext (Prod.ext (dx _ _ (fun q=>v (true,q))) (dy _ _ (fun q=>v (false,q))))
  have e:=p.potentialExcessive nw rr p.dynamics.spatial (unitGraph complete _ _ _ _) (unitEach _ _ _ _)
  refine ⟨H,z,h,e,?_,fun _ q x=>actionInitial l p.dynamics.feller q x⟩
  intro x
  obtain ⟨o,rfl⟩:=covered x
  have k:=e.nonnegative (embed o)
  rw [graphValueAt l p.dynamics.regular.graph] at k ⊢
  have j:=(p.dynamics.positive o).trans (activeVertex l o)
  grind

#print axioms TreeLaw.criterion

end RealRestart.Transition

