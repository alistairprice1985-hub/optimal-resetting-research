import SemigroupSmooth

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open Filter Topology Short.RI Short.Vol
variable {α β γ φ ψ χ:ℝ→ℝ}

open Arbor
variable {F J H:Arbor.Tree ℝ} {l:Lengths c b d e}

def differentiate (F:Arbor.Tree ℝ) : Arbor.Tree ℝ :=
  ⟨deriv F.trunk,deriv F.bridge,deriv F.back,deriv F.side⟩

def secondCost (F:Arbor.Tree ℝ) : Arbor.Tree ℝ :=
  ⟨fun x=>|deriv (deriv F.trunk) x|,fun x=>|deriv (deriv F.bridge) x|,
   fun x=>|deriv (deriv F.back) x|,fun x=>|deriv (deriv F.side) x|⟩

theorem secondAt (F:Arbor.Tree ℝ) (o:Spot c b d e) :
    |o.get (differentiate (differentiate F))|=o.get (secondCost F) := by cases o <;>rfl

def FlatTest (L:ℝ) (φ:ℝ→ℝ) :=
  ContDiff ℝ 2 φ ∧ (∃u,φ =ᶠ[𝓝 0] fun _=>u) ∧ (∃u,φ =ᶠ[𝓝 L] fun _=>u)

theorem FlatTest.zero (p:FlatTest L φ) : deriv φ 0=0 ∧ deriv (deriv φ) 0=0 := by
  obtain ⟨_,q⟩:=p.2.1
  exact flatDeriv q

theorem FlatTest.fin (p:FlatTest L φ) : deriv φ L=0 ∧ deriv (deriv φ) L=0 := by
  obtain ⟨_,q⟩:=p.2.2
  exact flatDeriv q

theorem FlatTest.shift (p:FlatTest L φ) (l:0≤L) (a:ℝ) :
    Curve L (pair a φ (fun _=>1)) (deriv φ) (deriv (deriv φ)) := by
  have j:=smoothCurve l p.1
  refine ⟨⟨j.pos.ok,?_⟩,j.spd⟩
  intro x i
  unfold pair
  rw [j.pos.eqn _ i]
  grind

theorem FlatTest.cost (p:FlatTest L φ) :
    EdgeC L (fun x=>|deriv (deriv φ) x|) := by
  have j:ContDiff ℝ 1 (deriv φ):=p.1.deriv'
  exact edgeIff.mpr (j.continuous_deriv le_rfl).abs.continuousOn

structure FlatGraph (c b d e:ℝ) (F:Arbor.Tree ℝ) : Prop where
  tr : FlatTest c F.trunk
  br : FlatTest b F.bridge
  ba : FlatTest d F.back
  si : FlatTest e F.side
  joint : F.trunk c=F.bridge 0 ∧ F.trunk c=F.side 0 ∧ F.bridge b=F.back 0

theorem FlatGraph.graph (g:FlatGraph c b d e F) : CGraph c b d e F :=
  graphIff.mpr ⟨edgeIff.mpr g.tr.1.continuous.continuousOn,edgeIff.mpr g.br.1.continuous.continuousOn,
    edgeIff.mpr g.ba.1.continuous.continuousOn,edgeIff.mpr g.si.1.continuous.continuousOn,g.joint⟩

theorem FlatGraph.shape (g:FlatGraph c b d e F) (l:Lengths c b d e) :
    Shape c b d e (center F) (differentiate F) (differentiate (differentiate F)) := by
  have h:C₀ c b d e (center F):=g.graph
  refine ⟨g.tr.shift l.cp.le _,g.br.shift l.b₀ _,g.ba.shift l.d₀ _,g.si.shift l.e₀ _,
    ⟨h.fork,h.joint,?_,?_⟩,h.tip,g.ba.fin.1,g.si.fin.1⟩
  · dsimp only [differentiate]
    rw [g.tr.fin.1,g.br.zero.1,g.si.zero.1,add_zero]
  exact g.br.fin.1.trans g.ba.zero.1.symm

theorem FlatGraph.zeroCost (g:FlatGraph c b d e F) : C₀ c b d e (secondCost F) := by
  refine ⟨g.tr.cost,g.br.cost,g.ba.cost,g.si.cost,?_,⟨?_,?_⟩,?_⟩ <;>
    simp only [secondCost,g.tr.zero.2,g.tr.fin.2,g.br.zero.2,g.br.fin.2,g.ba.zero.2,g.si.zero.2,
      abs_zero]

#print axioms FlatGraph.shape
#print axioms FlatGraph.zeroCost

end RealRestart.Transition

