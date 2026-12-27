import SemigroupReal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

/-- An orthogonal drawing of the physical metric tree. Coordinates are
    used only to give a compact realization of the glued topology. -/
def coords : Spot c b d e → ℝ × ℝ
  | .trunk x _ => (x,0)
  | .bridge x _ => (c+x,0)
  | .back x _ => (c+b+x,0)
  | .side x _ => (c,x)

abbrev Space (c b d e:ℝ) :=
  ↥(Set.range (coords (c:=c) (b:=b) (d:=d) (e:=e)))

def embed (o:Spot c b d e) : Space c b d e := ⟨coords o,o,rfl⟩

theorem covered (x:Space c b d e) : ∃ o,embed o=x := by
  obtain ⟨o,h⟩:=x.property
  exact ⟨o,Subtype.ext h⟩

theorem picture (c b d e:ℝ) :
    Set.range (coords (c:=c) (b:=b) (d:=d) (e:=e)) =
    (fun x:ℝ=>(x,(0:ℝ))) '' Set.Icc 0 c ∪
    (fun x:ℝ=>(c+x,(0:ℝ))) '' Set.Icc 0 b ∪
    (fun x:ℝ=>(c+b+x,(0:ℝ))) '' Set.Icc 0 d ∪
    (fun x:ℝ=>(c,x)) '' Set.Icc 0 e := by
  ext z
  constructor
  · rintro ⟨o,rfl⟩
    cases o with
    | trunk x p => exact Or.inl (Or.inl (Or.inl ⟨x,p,rfl⟩))
    | bridge x p => exact Or.inl (Or.inl (Or.inr ⟨x,p,rfl⟩))
    | back x p => exact Or.inl (Or.inr ⟨x,p,rfl⟩)
    | side x p => exact Or.inr ⟨x,p,rfl⟩
  rintro (((⟨x,p,rfl⟩|⟨x,p,rfl⟩)|⟨x,p,rfl⟩)|⟨x,p,rfl⟩)
  · exact ⟨.trunk x p,rfl⟩
  · exact ⟨.bridge x p,rfl⟩
  · exact ⟨.back x p,rfl⟩
  exact ⟨.side x p,rfl⟩

instance spaceCompact : CompactSpace (Space c b d e) := by
  apply isCompact_iff_compactSpace.mp
  rw [picture]
  refine ((IsCompact.union (IsCompact.union (IsCompact.union ?_ ?_) ?_) ?_))
  · exact isCompact_Icc.image (continuous_id.prodMk continuous_const)
  · exact isCompact_Icc.image ((continuous_const.add continuous_id).prodMk continuous_const)
  · exact isCompact_Icc.image ((continuous_const.add continuous_id).prodMk continuous_const)
  exact isCompact_Icc.image (continuous_const.prodMk continuous_id)

structure Lengths (c b d e:ℝ) : Prop where
  cp : 0<c
  b₀ : 0≤b
  d₀ : 0≤d
  e₀ : 0≤e

def target (l:Lengths c b d e) : Space c b d e := embed (.trunk 0 ⟨le_rfl,l.cp.le⟩)
def start (l:Lengths c b d e) : Space c b d e := embed (.back 0 ⟨le_rfl,l.d₀⟩)

theorem activeVertex (l:Lengths c b d e) (o:Spot c b d e) :
    o.active ↔ embed o ≠ target l := by
  have :=l.cp
  have :=l.b₀
  cases o with
  | trunk x p =>
    have :=p.1
    simp only [Spot.active,embed,target,coords]
    grind
  | bridge x p =>
    have :=p.1
    simp only [Spot.active,embed,target,coords]
    grind
  | back x p =>
    have :=p.1
    simp only [Spot.active,embed,target,coords]
    grind
  | side x p =>
    simp only [Spot.active,embed,target,coords]
    grind

#print axioms spaceCompact

end RealRestart.Transition

