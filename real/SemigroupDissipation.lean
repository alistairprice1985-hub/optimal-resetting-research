import SemigroupCadlagReal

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

open Short.RI Short.Vol
variable {F G D : Arbor.Tree ℝ} {m n j α z:ℝ}

/-- A comparison principle allowing a possibly discontinuous generator value V.
    The sign is enough to pass from the elliptic comparison to the time evolution. -/
theorem compareTrack {P:ℕ→Arbor.Tree ℝ} {h:ℝ} (a:Acts c b d e r W F V)
    (g:∀ o:Spot c b d e,o.get V≤0) (ph:Clock d r h)
    (p:Track c b d e h⁻¹ r W P) (x:P 0=F) (k:ℕ) :
    ∀ o:Spot c b d e,o.get (P k)≤o.get F := by
  induction k with
  | zero => intro o;rw [x]
  | succ k ih =>
    obtain ⟨_,i⟩:=p k
    obtain ⟨_,e0⟩:=a h⁻¹
    have b0:(P k).back 0≤F.back 0:=ih (.back 0 ⟨le_rfl,ph.base⟩)
    have y:=combine e0 i complete (-1)
    have q:Each c b d e (mix (-1) F (P (k+1))):=by
      apply y.pos complete ph.inv
      apply posOf
      intro o
      rw [o.mixAt,o.mixAt,o.feedAt,o.feedAt]
      have :=mul_le_mul_of_nonneg_left b0 ph.charge
      have :=mul_le_mul_of_nonneg_left (ih o) (sub_nonneg.mpr ph.cap)
      have :=g o
      grind
    intro o
    have :=posAt q o
    rw [o.mixAt] at this
    grind

theorem dissipation (p:Stopped.Semigroup c b d e r W T) (nw:Network c b d e W)
    (rr:0≤r) (a:Acts c b d e r W F V) (g:∀ o:Spot c b d e,o.get V≤0)
    (i:0≤t) (o:Spot c b d e) : o.get (T t F)≤o.get F := by
  obtain ⟨D₀⟩:=frame complete nw rr
  obtain ⟨N⟩:=free (R:=ℝ)
  have s:=a.strong.c₀ complete nw.lengths
  rw [p.unique (D₀.semigroup N) complete nw rr s i o]
  have m:=a.strong.reg complete
  apply (D₀.flowLim N t m o).le (Lim.const _ _)
  apply D₀.event
  intro h v
  exact compareTrack a g v (D₀.walk _ m h v) (D₀.start _ _) _ o

theorem weakEstimate (p:TreeLaw l r W T U κ) (nw:Network c b d e W) (rr:0≤r)
    (a:Acts c b d e r W F V) (v:C₀ c b d e G)
    (g:∀ o:Spot c b d e,o.get V≤o.get G) (i:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t → t≤δ → ∀o:Spot c b d e,
      o.get (T t F)≤o.get F+t*(o.get G+ε) := by
  obtain ⟨H,h,d0,_⟩:=p.dynamics.inverse G v.graph
  have j:=h.negative complete
  have s:=a.affine j complete 1
  have y (o:Spot c b d e):o.get (mix 1 V (opposite G))≤0:=by
    rw [o.mixAt,o.oppositeAt]
    have :=g o
    grind
  have k:=p.dynamics.killed
  obtain ⟨δ,u,w⟩:=(k.generator H _ d0 (oppositeZero v)).mpr j ε i
  refine ⟨δ,u,?_⟩
  intro t i₀ z o
  have e:=dissipation k.toSemigroup nw rr s y i₀.le o
  rw [k.linear t i₀.le _ _ (a.strong.reg complete) (j.strong.reg complete) _ o,
    o.mixAt,o.mixAt] at e
  have m:=w t i₀ z o
  rw [o.mixAt,o.oppositeAt] at m
  grind

#print axioms weakEstimate

end RealRestart.Transition

