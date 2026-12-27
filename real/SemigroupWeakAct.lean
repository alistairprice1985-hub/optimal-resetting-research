import SemigroupDissipation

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

def ratio (J W:Arbor.Tree ℝ) : Arbor.Tree ℝ :=
  ⟨fun x=>J.trunk x/W.trunk x,fun x=>J.bridge x/W.bridge x,
    fun x=>J.back x/W.back x,fun x=>J.side x/W.side x⟩

theorem ratioAt (o:Spot c b d e) (J W:Arbor.Tree ℝ) :
    o.get (ratio J W)=o.get J/o.get W := by cases o <;>rfl

theorem floorAt (nw:Network c b d e W) (o:Spot c b d e) : 1≤o.get W := by
  cases o with
  | trunk x p => exact nw.trunk.floor _ p
  | bridge x p => exact nw.bridge.floor _ p
  | back x p => exact nw.back.floor _ p
  | side x p => exact nw.side.floor _ p

theorem curveAct {φ ψ χ ω:ℝ→ℝ} (j:0≤L) (w:Density L ω) (p:Curve L φ ψ χ) (z s r:ℝ) :
    Poisson L s ω (pair (-1) (refuel s r z φ)
      (pair 1 (refuel 0 r z φ) (fun x=>χ x/ω x))) φ ψ := by
  refine ⟨j,w.floor,p.pos,?_⟩
  have e (x:ℝ) (k:Inside L x):χ x=ω x*(s*φ x-pair (-1) (refuel s r z φ)
      (pair 1 (refuel 0 r z φ) (fun x=>χ x/ω x)) x):=by
    have i:0<ω x:=lt_of_lt_of_le zero_lt_one (w.floor _ k)
    have y:ω x*(χ x/ω x)=χ x:=by rw [mul_comm];exact div_mul_cancel₀ _ i.ne'
    unfold pair refuel
    grind
  exact p.spd.eq complete (p.spd.ok.agree (fun x h=>(e _ h).symm)) e

theorem shapeAct (nw:Network c b d e W) (p:Shape c b d e F H J) (r:ℝ) :
    Acts c b d e r W F (mix 1 (feed 0 r F) (ratio J W)) := by
  obtain ⟨i,k,q,t⟩:=nw.lengths
  intro s
  exact ⟨H,curveAct i nw.trunk p.tr _ _ _,curveAct k nw.bridge p.br _ _ _,
    curveAct q nw.back p.ba _ _ _,curveAct t nw.side p.si _ _ _,p.join,p.end0,p.tip⟩

theorem weakUpper (p:TreeLaw l r W T U κ) (nw:Network c b d e W) (rr:0≤r)
    (a:Shape c b d e (center F) H J) (u:Each c b d e F) (k:r*F.back 0=0)
    (v:C₀ c b d e G) (g:∀ o:Spot c b d e,|o.get J|≤o.get G) (i:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t → t≤δ → ∀o:Spot c b d e,
      o.get (absorb T t F)≤o.get F+t*(o.get G+ε) := by
  have y (o:Spot c b d e):o.get (mix 1 (feed 0 r (center F)) (ratio J W))≤o.get G:=by
    have d₀:=floorAt nw o
    have q:=g o
    have h:=mul_nonneg (le_trans (abs_nonneg _) q) (sub_nonneg.mpr d₀)
    have h₁:o.get J/o.get W≤o.get G:=by
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one d₀)).mpr
      have :=le_trans (le_abs_self _) q
      grind
    have :=mul_nonneg rr (posAt u o)
    rw [o.mixAt,o.feedAt,ratioAt,o.centerAt,
      show (center F).back 0=F.back 0-F.trunk 0 by dsimp [center,mix,pair,unit];grind]
    grind
  obtain ⟨δ,j,w⟩:=weakEstimate p nw rr (shapeAct nw a r) v y i
  refine ⟨δ,j,?_⟩
  intro t k m o
  have :=w t k m o
  rw [o.centerAt] at this
  rw [absorb,o.mixAt,o.oneGet]
  grind

#print axioms weakUpper

end RealRestart.Transition

